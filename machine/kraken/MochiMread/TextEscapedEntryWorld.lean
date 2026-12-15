import MochiMread.TextEscapedDispatch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] runsWith

structure TextEscapedEntryInputs (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutTextBytes
  codeOwned : ∀ index, index<readerPutTextBytes.length → retained (base.toBitVec+BitVec.ofNat 64 index)
  savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
    ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  slots : PutSliceStackWords data 2
  callSlot : ∃ old : Int, Mem.loadInt (textPrologueData data).dmem
    ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old
  escaped : data.regs.rdi.toBitVec.getLsbD 62=true

structure TextEscapedCallReady (data : MachineData) (base : Int64) (state : MachineState) : Prop where
  memory : state.data.dmem=(textEscapedCallData data base).dmem
  vectors : state.data.zmms=data.zmms
  registers : state.data.regs=(textEscapedCallData data base).regs

/-- The actual escaped entry completes in the same advisory process world as the text body. -/
theorem text_escaped_prefix_world (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (initial : OutputWorld) (inputs : TextEscapedEntryInputs retained data base) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+Int64.ofInt (-1968) ∧
        TextEscapedCallReady data base final.cpu ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨old,slot⟩ := inputs.callSlot
  apply text_cpu_block_world (base+Int64.ofInt (-1968)) (TextEscapedCallReady data base) 8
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

theorem text_escaped_prefix_safe (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (initial : OutputWorld) (inputs : TextEscapedEntryInputs retained data base) :
    ∀ steps, safePrefix textMachine
      (fun final => final.cpu.pc=base+Int64.ofInt (-1968) ∧
        TextEscapedCallReady data base final.cpu ∧ final.world=⟨initial,none⟩) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_escaped_prefix_world retained data base initial inputs)

theorem text_escaped_prefix_witness (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (initial : OutputWorld) (inputs : TextEscapedEntryInputs retained data base) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=base+Int64.ofInt (-1968) ∧
      TextEscapedCallReady data base final.cpu ∧ final.world=⟨initial,none⟩ :=
  text_eventually_witness _ _ (text_escaped_prefix_world retained data base initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_prefix_world
#print axioms Mochi.Machine.Mread.text_escaped_prefix_safe
#print axioms Mochi.Machine.Mread.text_escaped_prefix_witness
