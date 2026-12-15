import MochiMread.ChunkEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- Exact physical state after all original entry instructions on the large-chunk branch. -/
structure PutSliceChunkEntered (data current : MachineData) : Prop where
  memory : current.dmem=(putSlicePrologueData data).dmem
  vectors : current.zmms=data.zmms
  registers : current.regs={(putSlicePrologueData data).regs with
    rsi := data.regs.rsi-data.regs.rcx,r8 := data.regs.rdi+data.regs.rdx,r9 := data.regs.rcx}

/-- The original function reaches the actual chunk pending-flush entry with unchanged streams. -/
theorem put_slice_chunk_entry_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (world : OutputWorld)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (large : 262144≤data.regs.rcx.toNat) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=base+43 ∧ PutSliceChunkEntered data final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨data,base⟩,⟨world,none⟩⟩ := by
  let post := fun state : MachineState => PutSliceChunkEntered data state.data
  have native : runsWith (optionalCpuEngine errorCpu) (base+43) post 13 ⟨data,base⟩ := by
    apply put_slice_chunk_entry_exec owned data base (base+43) 0 post code codeOwned separate slots
    · intro offset listed
      have bounded : offset<43 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega
      exact relative_pc_ne base offset 43 (by omega) (by decide) (by omega)
    · exact lengthBound
    · exact offsetBound
    · exact large
    · intro current memory vectors registers
      exact runsWith_stop (optionalCpuEngine errorCpu) (base+43) post 0
        ⟨current,base+43⟩ rfl ⟨memory,vectors,registers⟩
  exact advice_cpu_block_world (base+43) post 13 ⟨data,base⟩ ⟨world,none⟩ rfl native

/-- Every finite prefix of the original large-chunk entry is safe. -/
theorem put_slice_chunk_entry_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (world : OutputWorld)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (large : 262144≤data.regs.rcx.toNat) :
    ∀ steps, safePrefix adviceMachine
      (fun final => final.cpu.pc=base+43 ∧ PutSliceChunkEntered data final.cpu.data ∧ final.world=⟨world,none⟩)
      steps ⟨⟨data,base⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_chunk_entry_world owned data base world code codeOwned separate slots lengthBound offsetBound large)

/-- The actual large-chunk entry has an inhabited physical continuation. -/
theorem put_slice_chunk_entry_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (world : OutputWorld)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (large : 262144≤data.regs.rcx.toNat) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=base+43 ∧ PutSliceChunkEntered data final.cpu.data ∧
      final.world=⟨world,none⟩ :=
  advice_eventually_witness _ _ (put_slice_chunk_entry_world owned data base world code codeOwned separate slots lengthBound offsetBound large)

end Mochi.Machine.Mread
