import MochiMread.TextAdviceBegin
import MochiMread.AdviceBounds
import MochiMread.AdviceClearWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The text and slice functions access the same original opened-table globals. -/
abbrev TextAdviceMaps (memory : DataMem) (base : Int64) (count : Nat) : Prop :=
  PutSliceAdviceMaps memory (base+Int64.ofInt (-1568)) count

theorem text_advice_counter_shift (base : Int64) :
    (base+Int64.ofInt (-1568))+2119552=base+2117984 := by
  rw [Int64.add_assoc,show (Int64.ofInt (-1568)+2119552 : Int64)=2117984 by decide]

theorem text_advice_count_shift (base : Int64) :
    (base+Int64.ofInt (-1568))+2119560=base+2117992 := by
  rw [Int64.add_assoc,show (Int64.ofInt (-1568)+2119560 : Int64)=2117992 by decide]

theorem text_advice_opened_shift (base : Int64) :
    (base+Int64.ofInt (-1568))+2119584=base+2118016 := by
  rw [Int64.add_assoc,show (Int64.ofInt (-1568)+2119584 : Int64)=2118016 by decide]

theorem text_advice_count_word (memory : DataMem) (base : Int64) (count : Nat)
    (maps : TextAdviceMaps memory base count) :
    Mem.loadInt memory (base+2117992).toBitVec 8=some (count : Int) := by
  simpa only [text_advice_count_shift] using maps.countWord

theorem text_advice_descriptors (memory : DataMem) (base : Int64) (count : Nat)
    (maps : TextAdviceMaps memory base count) (index : Nat) (live : index<count) :
    ∃ descriptor address length : UInt64,
      Mem.loadInt memory ((base+2118016).toBitVec+BitVec.ofNat 64 index*8#64) 8=
        some (descriptor.toNat : Int) ∧
      Mem.loadInt memory descriptor.toBitVec 8=some (address.toNat : Int) ∧
      Mem.loadInt memory (descriptor.toBitVec+8#64) 8=some (length.toNat : Int) := by
  simpa only [text_advice_opened_shift] using maps.descriptors index live

theorem text_advice_cleared_word (memory : DataMem) (base : Int64) :
    Mem.loadInt (Mem.storeInt memory (base+2117984).toBitVec 8 0)
      (base+2117984).toBitVec 8=some 0 := by
  simpa only [text_advice_counter_shift] using
    put_slice_advice_cleared_word memory (base+Int64.ofInt (-1568))

theorem text_advice_slot_address (data : MachineData) (base : Int64) (index : Nat)
    (table : data.regs.rbx=(base+2118016).toUInt64) (cursor : data.regs.r8.toNat=index) :
    data.regs.rbx.toBitVec+data.regs.r8.toBitVec*8#64=
      (base+2118016).toBitVec+BitVec.ofNat 64 index*8#64 := by
  rw [table,Int64.toBitVec_toUInt64]
  have bits : data.regs.r8.toBitVec=BitVec.ofNat 64 index := by rw [←cursor]; simp
  rw [bits]

theorem text_advice_index_next (data : MachineData) (count index : Nat)
    (bounded : count≤24) (live : index<count) (cursor : data.regs.r8.toNat=index) :
    (data.regs.r8+1).toNat=index+1 := by
  rw [UInt64.toNat_add,cursor]
  change (index+1)%2^64=index+1
  exact Nat.mod_eq_of_lt (by omega)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_advice_counter_shift
#print axioms Mochi.Machine.Mread.text_advice_count_shift
#print axioms Mochi.Machine.Mread.text_advice_opened_shift
#print axioms Mochi.Machine.Mread.text_advice_count_word
#print axioms Mochi.Machine.Mread.text_advice_descriptors
#print axioms Mochi.Machine.Mread.text_advice_cleared_word
#print axioms Mochi.Machine.Mread.text_advice_slot_address
#print axioms Mochi.Machine.Mread.text_advice_index_next
