import MochiMread.PutSliceSmallAdmission

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual counter ADD updates RAX while admitting every modeled arithmetic flag choice. -/
theorem put_slice_counter_add_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+135≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rcx+data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+138⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+135⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_zero_scalar_fetch_135 _ base code) ?_
  simp_mmap_at
  apply resume <;> rfl

/-- The native touched-counter path adds any admitted small length and takes its real continuing guard. -/
theorem put_slice_tick_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [128,135,138,145,151] → base+Int64.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (value.toNat : Int))
    (bounded : (data.regs.rcx+value).toNat≤262143)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.rcx+value).toBitVec.toInt →
      current.zmms=data.zmms → current.regs={data.regs with rax := data.regs.rcx+value} →
      runsWith execute stop post fuel ⟨current,base+235⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+128⟩ := by
  apply put_slice_counter_load_exec execute executor data base stop value (fuel+4) post code
    (outside 128 (by decide)) word
  intro loaded loadMemory loadVectors loadRegisters
  apply put_slice_counter_add_exec execute executor loaded base stop (fuel+3) post
    (by simpa only [loadMemory] using code) (outside 135 (by decide))
  intro added addMemory addVectors addRegisters
  have originalMemory : added.dmem=data.dmem := addMemory.trans loadMemory
  have actualRegisters : added.regs={data.regs with rax := data.regs.rcx+value} := by
    rw [addRegisters,loadRegisters]
  apply put_slice_counter_store_exec execute executor added base stop (value.toNat : Int) (fuel+2) post
    (by simpa only [originalMemory] using code) (outside 138 (by decide))
    (by simpa only [originalMemory] using word)
  intro stored storeMemory storeVectors storeRegisters
  let after := Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.rcx+value).toBitVec.toInt
  have storedMemory : stored.dmem=after := by
    simpa only [originalMemory,actualRegisters,after] using storeMemory
  have codeAfter : BytesAt stored.dmem base.toBitVec readerPutSliceBytes := by
    rw [storedMemory]
    intro i inside
    have frame := Mem.get?_storeInt_of_ne data.dmem (base+2119552).toBitVec
      (base.toBitVec+BitVec.ofNat 64 i) 8 (data.regs.rcx+value).toBitVec.toInt
      (fun j small => put_slice_counter_code_disjoint base i j
        (by simpa only [show readerPutSliceBytes.length=837 by rfl] using inside) small)
    exact frame.trans (code i inside)
  apply put_slice_counter_guard_exec execute executor stored base stop fuel post codeAfter
    ⟨outside 145 (by decide),outside 151 (by decide)⟩
  intro checked memory vectors registers
  have small : stored.regs.rax.toNat≤262143 := by
    simpa only [storeRegisters,actualRegisters] using bounded
  simp only [small,↓reduceIte]
  apply resume checked (memory.trans storedMemory)
    (vectors.trans (storeVectors.trans (addVectors.trans loadVectors)))
  rw [registers,storeRegisters,actualRegisters]

end Mochi.Machine.Mread
