import MochiMread.TextLatinPrefixMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure TextLatinSpanInputs (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (savedRbx savedRbp : UInt64) : Prop where
  prefixInputs : TextLatinPrefixInputs caller base size offset pointer counter count
  resources : TextLatinStreamResources owned caller base (pointer+offset) bytes
  length : bytes.size=caller.regs.r9.toNat
  nonwrapping : (pointer+offset).toNat+bytes.size<18446744073709551616
  separate : ∀ address, owned address → ∀ slot, slot<8 →
    address≠(base+2117984).toBitVec+BitVec.ofNat 64 slot
  pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList
  countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int)
  slots : TextLatinSlots caller.dmem base
  bound : pending.size≤65536
  stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
    owned ((caller.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index)
  rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int)
  rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int)
  returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt
  outside : ∀ position : Nat, position∈[267,271,272,273] → base+Int64.ofNat position≠stop

/-- Every admitted represented Latin span executes all original bounds, advice, streaming and caller-return instructions. -/
theorem text_latin_from_span_world (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (inputs : TextLatinSpanInputs owned caller base stop size offset pointer counter count bytes pending savedRbx savedRbp) :
    Eventually textMachine
      (TextLatinCompleteResult owned caller base stop (pointer+offset) bytes initial pending savedRbx savedRbp)
      ⟨⟨caller,base+62⟩,⟨initial,none⟩⟩ := by
  have entered := text_latin_prefix_world caller base size offset pointer counter count initial inputs.prefixInputs
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,output⟩ result
  have sameWorld := result.output
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have lengthWord : UInt64.ofNat bytes.size=caller.regs.r9 := by
    rw [inputs.length]
    simp
  have sourceGuard : ((pointer+offset).toNat<(caller.regs.r9+(pointer+offset)).toNat) ↔ 0<bytes.size := by
    simpa only [←inputs.length] using
      text_latin_initial_guard (pointer+offset) caller.regs.r9 (by simpa only [inputs.length] using inputs.nonwrapping)
  have location : pc=base+(if 0<bytes.size then 216 else 267) := by
    simpa only [sourceGuard] using result.continuation
  have resources := result.streamResources inputs.resources inputs.separate
  have stack : current.regs.rsp=caller.regs.rsp := result.frame.stack
  have stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      owned ((current.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index) := by
    simpa only [stack] using inputs.stackOwned
  have rbxWord := result.savedWord inputs.separate 16 (savedRbx.toNat : Int)
    (inputs.stackOwned 16 (by decide)) inputs.rbxWord
  have rbpWord := result.savedWord inputs.separate 24 (savedRbp.toNat : Int)
    (inputs.stackOwned 24 (by decide)) inputs.rbpWord
  have returnWord := result.savedWord inputs.separate 32 stop.toInt
    (inputs.stackOwned 32 (by decide)) inputs.returnWord
  have pendingAt := result.pendingAt inputs.bound inputs.pendingAt
  have countWord := result.countWord inputs.countWord
  have slots := result.slots inputs.slots
  have ending : current.regs.r9=(pointer+offset)+UInt64.ofNat bytes.size := by
    have actual := result.frame.r9
    change current.regs.r9=caller.regs.r9+(pointer+offset) at actual
    rw [actual,lengthWord,UInt64.add_comm]
  have restored := result.restoredFrame savedRbx savedRbp inputs.separate
  by_cases positive : 0<bytes.size
  · rw [if_pos positive] at location
    subst pc
    have completed := text_latin_complete_world owned current base stop (pointer+offset) bytes initial pending
      savedRbx savedRbp resources positive result.source ending result.buffer result.descriptor pendingAt countWord
      slots inputs.bound stackOwned rbxWord rbpWord returnWord inputs.outside
    apply eventually_weaken textMachine _ _ _ ?_ completed
    intro final completed
    exact completed.rebase restored
  · rw [if_neg positive] at location
    subst pc
    have empty : bytes=ByteArray.empty := ByteArray.size_eq_zero_iff.mp (by omega)
    subst bytes
    have endingEmpty : current.regs.r9=pointer+offset := by simpa using ending
    have completed := text_latin_empty_world owned current base stop (pointer+offset) initial pending savedRbx savedRbp
      resources.code result.source endingEmpty result.buffer result.descriptor pendingAt countWord slots inputs.bound
      stackOwned rbxWord rbpWord returnWord inputs.outside
    apply eventually_weaken textMachine _ _ _ ?_ completed
    intro final completed
    exact completed.rebase restored

theorem text_latin_from_span_safe (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (inputs : TextLatinSpanInputs owned caller base stop size offset pointer counter count bytes pending savedRbx savedRbp) :
    ∀ steps, safePrefix textMachine (TextLatinCompleteResult owned caller base stop (pointer+offset) bytes initial pending savedRbx savedRbp)
      steps ⟨⟨caller,base+62⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_from_span_world owned caller base stop size offset pointer counter count bytes pending
    savedRbx savedRbp initial inputs)

theorem text_latin_from_span_witness (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray)
    (savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (inputs : TextLatinSpanInputs owned caller base stop size offset pointer counter count bytes pending savedRbx savedRbp) :
    ∃ final : WorldState ProcessWorld, (TextLatinCompleteResult owned caller base stop (pointer+offset) bytes initial pending savedRbx savedRbp) final :=
  text_eventually_witness _ _ (text_latin_from_span_world owned caller base stop size offset pointer counter count bytes pending
    savedRbx savedRbp initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_from_span_world

#print axioms Mochi.Machine.Mread.text_latin_from_span_safe
#print axioms Mochi.Machine.Mread.text_latin_from_span_witness
