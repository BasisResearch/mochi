import MochiMread.TextTouchedGlobals
import MochiMread.TextTouchedGuard
import MochiMread.TextTouchedAdd

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual five-instruction tick prefix writes its native sum and dispatches both real guard outcomes. -/
theorem text_latin_tick_dispatch_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ offset : Nat, offset ∈ [94,101,104,111,117] → base+Int64.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8 (data.regs.r9+value).toBitVec.toInt →
      current.zmms=data.zmms → current.regs={data.regs with rax := data.regs.r9+value} →
      runsWith execute stop post fuel ⟨current,base+(if (data.regs.r9+value).toNat≤262143 then 186 else 119)⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+94⟩ := by
  apply text_latin_counter_load_exec execute executor data base stop value (fuel+4) post code
    (outside 94 (by decide)) word
  intro loaded loadMemory loadVectors loadRegisters
  apply text_latin_counter_add_exec execute executor loaded base stop (fuel+3) post
    (by simpa only [loadMemory] using code) (outside 101 (by decide))
  intro added addMemory addVectors addRegisters
  have originalMemory : added.dmem=data.dmem := addMemory.trans loadMemory
  have actualRegisters : added.regs={data.regs with rax := data.regs.r9+value} := by
    rw [addRegisters,loadRegisters]
  apply text_latin_counter_store_exec execute executor added base stop (value.toNat : Int) (fuel+2) post
    (by simpa only [originalMemory] using code) (outside 104 (by decide))
    (by simpa only [originalMemory] using word)
  intro stored storeMemory storeVectors storeRegisters
  let after := Mem.storeInt data.dmem (base+2117984).toBitVec 8 (data.regs.r9+value).toBitVec.toInt
  have storedMemory : stored.dmem=after := by
    simpa only [originalMemory,actualRegisters,after] using storeMemory
  have codeAfter : BytesAt stored.dmem base.toBitVec readerPutTextBytes := by
    rw [storedMemory]
    intro i inside
    have frame := Mem.get?_storeInt_of_ne data.dmem (base+2117984).toBitVec
      (base.toBitVec+BitVec.ofNat 64 i) 8 (data.regs.r9+value).toBitVec.toInt
      (fun j small => text_latin_touched_code_disjoint base i j
        (by simpa only [show readerPutTextBytes.length=447 by rfl] using inside) small)
    exact frame.trans (code i inside)
  apply text_latin_counter_guard_exec execute executor stored base stop fuel post codeAfter
    ⟨outside 111 (by decide),outside 117 (by decide)⟩
  intro checked memory vectors registers
  have next := resume checked (memory.trans storedMemory)
    (vectors.trans (storeVectors.trans (addVectors.trans loadVectors)))
    (by rw [registers,storeRegisters,actualRegisters])
  simpa only [storeRegisters,actualRegisters] using next

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_tick_dispatch_exec
