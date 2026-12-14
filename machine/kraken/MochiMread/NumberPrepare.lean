import MochiMread.NumberGenerationLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- All six actual alignment instructions retain the complete data state. -/
theorem put_number_nops_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [18,25,36,47,58,69] → base+Int64.ofNat offset ≠ stop)
    (resume : runsWith execute stop post fuel ⟨data,base+80⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+18⟩ := by
  refine runsWith_reader_scalar_step executor (outside 18 (by decide))
    (put_number_original_fetch_18 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 25 (by decide))
    (put_number_original_fetch_25 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 36 (by decide))
    (put_number_original_fetch_36 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 47 (by decide))
    (put_number_original_fetch_47 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 58 (by decide))
    (put_number_original_fetch_58 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 69 (by decide))
    (put_number_original_fetch_69 data.dmem base code) ?_
  simp_mmap_at
  exact resume

/-- The native XOR and LEA initialize the exact count and red-zone scratch pointer. -/
theorem put_number_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [11,13,18,25,36,47,58,69] → base+Int64.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := 0,r8 := data.regs.rsp-32} →
      runsWith execute stop post fuel ⟨current,base+80⟩) :
    runsWith execute stop post (fuel+8) ⟨data,base+11⟩ := by
  refine runsWith_reader_scalar_step executor (outside 11 (by decide))
    (put_number_original_fetch_11 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 13 (by decide))
    (put_number_original_fetch_13 data.dmem base code) ?_
  simp_mmap_at
  refine put_number_nops_exec execute executor _ base stop fuel post ?_ ?_ ?_
  · exact code
  · intro offset member
    apply outside offset
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    omega
  · refine resume _ rfl rfl ?_
    have offset : data.regs.rsp+18446744073709551584=data.regs.rsp-32 := by
      apply UInt64.toBitVec_inj.mp
      change data.regs.rsp.toBitVec+18446744073709551584#64=data.regs.rsp.toBitVec-32#64
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (fun value : BitVec 64 => data.regs.rsp.toBitVec+value) (by decide)
    simp only [offset]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_nops_exec
#print axioms Mochi.Machine.Mread.put_number_prepare_exec
