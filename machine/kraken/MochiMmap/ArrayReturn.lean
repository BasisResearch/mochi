import MochiMmap.ByteArrayABI

namespace Mochi.Machine.Mmap

/-- A returned exact Lean byte array, the selected caller-owned bytes and
System V stack/callee-saved general-purpose registers. -/
structure ArrayReturn (owned : BitVec 64 → Prop) (caller : MachineData)
    (B : ByteArray) (t : MachineState) : Prop where
  array : ByteArrayMemory t.data.dmem t.data.regs.rax B
  memory : ∀ p, owned p → t.data.dmem.get? p = caller.dmem.get? p
  stack : t.data.regs.rsp.toBitVec = caller.regs.rsp.toBitVec+8
  rbx : t.data.regs.rbx = caller.regs.rbx
  rbp : t.data.regs.rbp = caller.regs.rbp
  r12 : t.data.regs.r12 = caller.regs.r12
  r13 : t.data.regs.r13 = caller.regs.r13
  r14 : t.data.regs.r14 = caller.regs.r14
  r15 : t.data.regs.r15 = caller.regs.r15

theorem ArrayReturn.of_result (owned : BitVec 64 → Prop) (caller : MachineData)
    (mem : DataMem) (vectors : RegZmms) (pointer : UInt64) (B : ByteArray) (t : MachineState)
    (harray : ByteArrayMemory mem pointer B)
    (hframe : ∀ p, owned p → mem.get? p = caller.dmem.get? p)
    (h : U8Result { caller with dmem := mem, zmms := vectors } pointer t) :
    ArrayReturn owned caller B t := by
  rcases h with ⟨ha,hm,_,hs,hb,hp,h12,h13,h14,h15⟩
  refine ⟨?_,?_,hs,hb,hp,h12,h13,h14,h15⟩
  · simpa only [ha,hm] using harray
  · intro p hp
    simpa only [hm] using hframe p hp

/-- A stronger selected frame can be related back to the original caller
memory while retaining its complete return and array representation. -/
theorem ArrayReturn.rebase {owned resources : BitVec 64 → Prop} {caller : MachineData}
    {before : DataMem} {B : ByteArray} {t : MachineState}
    (h : ArrayReturn resources { caller with dmem := before } B t)
    (hsubset : ∀ p, owned p → resources p)
    (hframe : ∀ p, owned p → before.get? p = caller.dmem.get? p) :
    ArrayReturn owned caller B t := by
  refine ⟨h.array,?_,h.stack,h.rbx,h.rbp,h.r12,h.r13,h.r14,h.r15⟩
  intro p hp
  exact (h.memory p (hsubset p hp)).trans (hframe p hp)

end Mochi.Machine.Mmap
