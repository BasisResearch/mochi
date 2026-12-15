import MochiMread.TextLatinBoundsWorld
import MochiMmap.HeaderLayout

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Both native accounting branches preserve every ordinary byte outside the actual counter word. -/
theorem text_latin_tick_memory_frame (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (final : WorldState ProcessWorld)
    (result : TextTickComplete data base counter world final) (address : BitVec 64)
    (separate : ∀ slot, slot<8 → address≠(base+2117984).toBitVec+BitVec.ofNat 64 slot) :
    final.cpu.data.dmem.get? address=data.dmem.get? address := by
  have memory := result.frame.memory
  change final.cpu.data.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8
    (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0) at memory
  rw [memory]
  exact Mem.get?_storeInt_of_ne _ _ _ 8 _ separate

theorem text_latin_tick_code_preserved (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (final : WorldState ProcessWorld)
    (result : TextTickComplete data base counter world final)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    BytesAt final.cpu.data.dmem base.toBitVec readerPutTextBytes := by
  intro index inside
  exact (text_latin_tick_memory_frame data base counter world final result _
    (fun slot bounded => text_latin_touched_code_disjoint base index slot
      (by simpa only [show readerPutTextBytes.length=447 by rfl] using inside) bounded)).trans
    (code index inside)

/-- The original object-pointer word survives both exact counter stores. -/
theorem text_latin_tick_pointer_preserved (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (final : WorldState ProcessWorld)
    (result : TextTickComplete data base counter world final) :
    Mem.loadInt final.cpu.data.dmem (base+2113872).toBitVec 8=
      Mem.loadInt data.dmem (base+2113872).toBitVec 8 := by
  have memory := result.frame.memory
  change final.cpu.data.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8
    (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0) at memory
  rw [memory]
  simpa only [Int64.toBitVec_add,show (2117984 : Int64).toBitVec=BitVec.ofNat 64 2117984 by rfl,
    show (2113872 : Int64).toBitVec=BitVec.ofNat 64 2113872 by rfl] using
    load_store_offsets_disjoint data.dmem base.toBitVec 2117984 2113872 8 8
      (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0)
      (by decide) (by decide) (by decide)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_tick_memory_frame
#print axioms Mochi.Machine.Mread.text_latin_tick_code_preserved
#print axioms Mochi.Machine.Mread.text_latin_tick_pointer_preserved
