import MochiMread.AdviceSetup

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The actual advice-loop entry selects the empty table or its first descriptor. -/
theorem put_slice_advice_begin_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[153,156,164,171,176] → base+.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2119560).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r10 := 0,rbp := (base+2119584).toUInt64,rdx := 4} →
      runsWith execute stop post fuel ⟨current,base+(if count=0 then 224 else 178)⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+153⟩ := by
  apply put_slice_advice_count_exec execute executor data base stop count (fuel+3) post code
    ⟨outside 153 (by decide),outside 156 (by decide)⟩ word
  intro counted countMemory countVectors countRegisters countFlag
  apply put_slice_advice_setup_exec execute executor counted base stop (fuel+1) post
    (by simpa only [countMemory] using code)
    ⟨outside 164 (by decide),outside 171 (by decide)⟩
  intro prepared memory vectors registers flags
  apply put_slice_advice_empty_guard_exec execute executor prepared base stop fuel post
    (by simpa only [memory,countMemory] using code) (outside 176 (by decide))
  have empty : (prepared.status.zf=true) ↔ count=0 := by
    rw [flags,countFlag,beq_iff_eq]
    constructor
    · exact UInt64.toBitVec_inj.mp
    · intro zero
      rw [zero]
      rfl
  have next := resume prepared (memory.trans countMemory) (vectors.trans countVectors)
    (by rw [registers,countRegisters])
  simpa only [empty] using next

/-- Both actual alignment NOPs reach the first mapping load without changing machine data. -/
theorem put_slice_advice_align_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+178≠stop ∧ base+181≠stop)
    (resume : runsWith execute stop post fuel ⟨data,base+192⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+178⟩ := by
  refine runsWith_reader_scalar_step executor outside.1
    (put_slice_advice_scalar_fetch_178 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2
    (put_slice_advice_scalar_fetch_181 _ base code) ?_
  simp_mmap_at
  exact resume

end Mochi.Machine.Mread
