import MochiMmap.OpenAttemptArguments

namespace Mochi.Machine.Mmap

/-- The resources retained between constructor open attempts. RBX holds the
current descriptor result and the ordinary caller-saved registers may vary. -/
structure OpenLoopFrame (owned : BitVec 64 → Prop) (before after : MachineData) : Prop where
  memory : ∀ p, owned p → after.dmem.get? p = before.dmem.get? p
  stack : after.regs.rsp = before.regs.rsp
  path : after.regs.rbp = before.regs.rbp
  r12 : after.regs.r12 = before.regs.r12
  r13 : after.regs.r13 = before.regs.r13
  r14 : after.regs.r14 = before.regs.r14
  r15 : after.regs.r15 = before.regs.r15

theorem OpenLoopFrame.refl (owned : BitVec 64 → Prop) (d : MachineData) : OpenLoopFrame owned d d :=
  ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem OpenLoopFrame.trans {owned : BitVec 64 → Prop} {a b c : MachineData}
    (hab : OpenLoopFrame owned a b) (hbc : OpenLoopFrame owned b c) : OpenLoopFrame owned a c :=
  ⟨fun p hp => (hbc.memory p hp).trans (hab.memory p hp),hbc.stack.trans hab.stack,
    hbc.path.trans hab.path,hbc.r12.trans hab.r12,hbc.r13.trans hab.r13,
    hbc.r14.trans hab.r14,hbc.r15.trans hab.r15⟩

theorem OpenLoopFrame.mono {small large : BitVec 64 → Prop} {before after : MachineData}
    (h : OpenLoopFrame large before after) (hsub : ∀ p, small p → large p) :
    OpenLoopFrame small before after :=
  ⟨fun p hp => h.memory p (hsub p hp),h.stack,h.path,h.r12,h.r13,h.r14,h.r15⟩

/-- An actual CALL and supplied System V return restore the exact original
stack pointer and selected memory outside the pushed return word. -/
theorem ByteReturn.nearLoopFrame (owned : BitVec 64 → Prop) (d : MachineData) (returnPC : Int64)
    (value : UInt8) (t : MachineState)
    (h : ByteReturn owned (nearCallData d returnPC) value t)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned d t.data := by
  refine ⟨?_,?_,h.rbp,h.r12,h.r13,h.r14,h.r15⟩
  · have hcall := nearCallData_memory owned d returnPC hseparate
    intro p hp
    exact (h.memory p hp).trans (hcall p hp)
  · apply UInt64.toBitVec_inj.mp
    have hs := h.stack
    change t.data.regs.rsp.toBitVec = (d.regs.rsp.toBitVec-8#64)+8#64 at hs
    exact hs.trans (BitVec.sub_add_cancel _ _)

theorem open_args_frame (owned : BitVec 64 → Prop) (d : MachineData) (af : Bool) :
    OpenLoopFrame owned d (openArgsData d af) :=
  ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem open_result_frame (owned : BitVec 64 → Prop) (d : MachineData)
    (reply : LinuxOpenReply) (af : Bool) : OpenLoopFrame owned d (openResultData d reply af) :=
  ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The concrete result state retains all resources required by the next
constructor stage, including the original selected caller memory and path. -/
theorem open_attempt_result_frame (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (d returned : MachineData) (reply : LinuxOpenReply) (argAF resultAF : Bool) (returnPC : Int64)
    (h : LibcOpenReturn owned errnoAddress (nearCallData (openArgsData d argAF) returnPC) reply
      ⟨returned,returnPC⟩)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned d (openResultData returned reply resultAF) := by
  have hlib := ByteReturn.nearLoopFrame owned (openArgsData d argAF) returnPC _ _ h.frame hseparate
  exact ((open_args_frame owned d argAF).trans hlib).trans (open_result_frame owned returned reply resultAF)

end Mochi.Machine.Mmap
