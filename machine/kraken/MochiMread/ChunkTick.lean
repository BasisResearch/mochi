import MochiMread.ChunkCounterGlobals
import MochiMread.ChunkCounterGuard
import MochiMread.ChunkCounterAdd

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual five-instruction tick prefix writes its native sum and dispatches both real guard outcomes. -/
theorem put_slice_chunk_tick_dispatch_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [524,531,534,541,547] → base+Int64.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.r12+value).toBitVec.toInt →
      current.zmms=data.zmms → current.regs={data.regs with rax := data.regs.r12+value} →
      runsWith execute stop post fuel ⟨current,base+(if (data.regs.r12+value).toNat≤262143 then 619 else 549)⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+524⟩ := by
  apply put_slice_chunk_counter_load_exec execute executor data base stop value (fuel+4) post code
    (outside 524 (by decide)) word
  intro loaded loadMemory loadVectors loadRegisters
  apply put_slice_chunk_counter_add_exec execute executor loaded base stop (fuel+3) post
    (by simpa only [loadMemory] using code) (outside 531 (by decide))
  intro added addMemory addVectors addRegisters
  have originalMemory : added.dmem=data.dmem := addMemory.trans loadMemory
  have actualRegisters : added.regs={data.regs with rax := data.regs.r12+value} := by
    rw [addRegisters,loadRegisters]
  apply put_slice_chunk_counter_store_exec execute executor added base stop (value.toNat : Int) (fuel+2) post
    (by simpa only [originalMemory] using code) (outside 534 (by decide))
    (by simpa only [originalMemory] using word)
  intro stored storeMemory storeVectors storeRegisters
  let after := Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.r12+value).toBitVec.toInt
  have storedMemory : stored.dmem=after := by
    simpa only [originalMemory,actualRegisters,after] using storeMemory
  have codeAfter : BytesAt stored.dmem base.toBitVec readerPutSliceBytes := by
    rw [storedMemory]
    intro i inside
    have frame := Mem.get?_storeInt_of_ne data.dmem (base+2119552).toBitVec
      (base.toBitVec+BitVec.ofNat 64 i) 8 (data.regs.r12+value).toBitVec.toInt
      (fun j small => put_slice_counter_code_disjoint base i j
        (by simpa only [show readerPutSliceBytes.length=837 by rfl] using inside) small)
    exact frame.trans (code i inside)
  apply put_slice_chunk_counter_guard_exec execute executor stored base stop fuel post codeAfter
    ⟨outside 541 (by decide),outside 547 (by decide)⟩
  intro checked memory vectors registers
  have next := resume checked (memory.trans storedMemory)
    (vectors.trans (storeVectors.trans (addVectors.trans loadVectors)))
    (by rw [registers,storeRegisters,actualRegisters])
  simpa only [storeRegisters,actualRegisters] using next

end Mochi.Machine.Mread
