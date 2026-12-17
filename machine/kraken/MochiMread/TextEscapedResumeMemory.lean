import MochiMread.TextEscapedResume

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] runsWith

/-- The real four-instruction return dispatch retains the full span caller frame and its stored words. -/
theorem text_escaped_resume_memory_world (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (offset length : Nat) (flag : Bool) (world : ProcessWorld)
    (live : world.status=none)
    (result : SpanReturn owned (textEscapedCallData data base) offset length flag.toNat.toUInt64
      ⟨current,base+397⟩)
    (code : BytesAt current.dmem base.toBitVec readerPutTextBytes)
    (offsetBound : offset<2^64) (lengthBound : length<2^64) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if flag then 62 else 414) ∧
        SpanReturn owned (textEscapedCallData data base) offset length flag.toNat.toUInt64 final.cpu ∧
        final.cpu.data.regs.rdx=UInt64.ofNat offset ∧ final.cpu.data.regs.r9=UInt64.ofNat length ∧
        final.world=world ∧ final.cpu.data.dmem=current.dmem)
      ⟨⟨current,base+397⟩,world⟩ := by
  have stack := text_escaped_span_stack data base current result.caller.stack
  have offsetValue : (UInt64.ofNat offset).toNat=offset := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt offsetBound]
  have lengthValue : (UInt64.ofNat length).toNat=length := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt lengthBound]
  have offsetWord : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=
      some ((UInt64.ofNat offset).toNat : Int) := by
    rw [stack,offsetValue]
    exact result.offsetWord
  have lengthWord : Mem.loadInt current.dmem (current.regs.rsp+8).toBitVec 8=
      some ((UInt64.ofNat length).toNat : Int) := by
    rw [stack,lengthValue]
    exact result.lengthWord
  let stop := base+(if flag then 62 else 414)
  let post := fun state : MachineState =>
    SpanReturn owned (textEscapedCallData data base) offset length flag.toNat.toUInt64 state ∧
      state.data.regs.rdx=UInt64.ofNat offset ∧ state.data.regs.r9=UInt64.ofNat length ∧
      state.data.dmem=current.dmem
  apply eventually_weaken textMachine _ _ _ ?_
    (text_cpu_block_world stop post 4 ⟨current,base+397⟩ world live ?_)
  · rintro final ⟨position,returned,sameWorld⟩
    exact ⟨position,returned.1,returned.2.1,returned.2.2.1,sameWorld,returned.2.2.2⟩
  · refine text_escaped_dispatch_exec current base stop (UInt64.ofNat offset) (UInt64.ofNat length)
      flag 0 post code ?_ offsetWord lengthWord result.value ?_
    · intro position listed
      have bounds : position≤408 ∧ position≥397 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega
      cases flag
      · exact relative_pc_ne base position 414 (by omega) (by decide) (by omega)
      · exact relative_pc_ne base position 62 (by omega) (by decide) (by omega)
    · intro after memory vectors registers
      apply runsWith_stop (optionalCpuEngine textCpu) stop post 0 ⟨after,stop⟩ rfl
      exact ⟨result.dispatched memory vectors registers,by rw [registers],by rw [registers],memory⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_resume_memory_world
