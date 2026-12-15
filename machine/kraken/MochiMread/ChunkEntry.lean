import MochiMread.ChunkPendingComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The native source LEA selects the chunk path for every length starting at262144. -/
theorem put_slice_chunk_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[30,34,41] → base+Int64.ofNat offset≠stop)
    (large : 262144≤data.regs.rcx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.rdi+data.regs.rdx} →
      runsWith execute stop post fuel ⟨current,base+43⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+30⟩ := by
  refine runsWith_reader_scalar_step executor (outside 30 (by decide))
    (put_slice_zero_scalar_fetch_30 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 34 (by decide))
    (put_slice_zero_scalar_fetch_34 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 41 (by decide))
    (put_slice_zero_scalar_fetch_41 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.rcx.toBitVec-262143#64=0#64 ↔ data.regs.rcx.toNat=262143 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : ¬(data.regs.rcx.toNat<262143 ∨ data.regs.rcx.toBitVec-262143#64=0#64) := by
    rw [equal]
    omega
  simp only [guard,↓reduceIte,Effects.All]
  exact resume _ rfl rfl rfl

/-- The original thirteen-instruction entry derives the complete chunk source and saved frame. -/
theorem put_slice_chunk_entry_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (outside : ∀ offset : Nat, offset∈[0,2,4,5,6,9,15,18,21,24,30,34,41] →
      base+Int64.ofNat offset≠stop)
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (large : 262144≤data.regs.rcx.toNat)
    (resume : ∀ current : MachineData, current.dmem=(putSlicePrologueData data).dmem →
      current.zmms=data.zmms → current.regs={(putSlicePrologueData data).regs with
        rsi := data.regs.rsi-data.regs.rcx,r8 := data.regs.rdi+data.regs.rdx,r9 := data.regs.rcx} →
      runsWith (optionalCpuEngine errorCpu) stop post fuel ⟨current,base+43⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+13) ⟨data,base⟩ := by
  let prepared := putSlicePrologueData data
  have frame := put_slice_prologue_frame owned data separate
  have preparedCode := bytesAt_frame frame codeOwned code
  apply put_slice_zero_prologue_exec owned data base stop (fuel+9) post code codeOwned separate slots
    (by
      intro offset listed
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega)
  apply put_slice_good_guards_exec _ error_scalar_executor prepared base stop (fuel+3) post preparedCode
    (by
      intro offset listed
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega)
    (by simpa only [prepared,put_slice_prologue_registers] using lengthBound)
    (by simpa only [prepared,put_slice_prologue_registers] using offsetBound)
  intro guarded guardMemory guardVectors guardRegisters
  have guardedCode : BytesAt guarded.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [guardMemory] using preparedCode
  apply put_slice_chunk_pointer_exec _ error_scalar_executor guarded base stop fuel post guardedCode
    (by
      intro offset listed
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega)
    (by simpa only [guardRegisters,prepared,put_slice_prologue_registers] using large)
  intro current memory vectors registers
  apply resume current
  · exact memory.trans guardMemory
  · exact vectors.trans (guardVectors.trans (put_slice_prologue_vectors data))
  · rw [registers,guardRegisters]
    simp only [prepared,put_slice_prologue_registers]

end Mochi.Machine.Mread
