import MochiMread.TextSpanWholeNarrow

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] runsWith

theorem text_escaped_narrow_prefix_world (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (initial : OutputWorld) (inputs : TextEscapedEntryInputs retained data base) :
    Eventually textNarrowMachine
      (fun final => final.cpu.pc=base+Int64.ofInt (-1968) ∧
        TextEscapedCallReady data base final.cpu ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨old,slot⟩ := inputs.callSlot
  apply text_narrow_cpu_block_world (base+Int64.ofInt (-1968)) (TextEscapedCallReady data base) 8
    ⟨data,base⟩ ⟨initial,none⟩ rfl
  refine text_escaped_entry_exec retained data base (base+Int64.ofInt (-1968)) old 0
    (TextEscapedCallReady data base) inputs.code inputs.codeOwned inputs.savesSeparate inputs.slots
    slot ?_ inputs.escaped ?_
  · intro position listed same
    have unequal : (Int64.ofNat position).toBitVec≠(Int64.ofInt (-1968)).toBitVec := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    apply unequal
    apply (BitVec.add_left_inj base.toBitVec).mp
    simpa only [Int64.toBitVec_add,BitVec.add_comm] using congrArg Int64.toBitVec same
  · intro current memory vectors registers
    exact runsWith_stop _ _ _ 0 _ rfl ⟨memory,vectors,registers⟩

theorem text_escaped_narrow_prefix_safe (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (initial : OutputWorld) (inputs : TextEscapedEntryInputs retained data base) :
    ∀ steps, safePrefix textNarrowMachine
      (fun final => final.cpu.pc=base+Int64.ofInt (-1968) ∧
        TextEscapedCallReady data base final.cpu ∧ final.world=⟨initial,none⟩) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_narrow_prefix_world retained data base initial inputs)

theorem text_escaped_narrow_prefix_witness (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (initial : OutputWorld) (inputs : TextEscapedEntryInputs retained data base) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=base+Int64.ofInt (-1968) ∧
      TextEscapedCallReady data base final.cpu ∧ final.world=⟨initial,none⟩ :=
  text_narrow_eventually_witness _ _ (text_escaped_narrow_prefix_world retained data base initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_narrow_prefix_world
#print axioms Mochi.Machine.Mread.text_escaped_narrow_prefix_safe
#print axioms Mochi.Machine.Mread.text_escaped_narrow_prefix_witness
