import MochiMmap.U64Loop

namespace Mochi.Machine.Mmap

/-- A C uint8_t result, the caller-owned memory, and the System V return frame. -/
structure ByteReturn (owned : BitVec 64 → Prop) (d : MachineData)
    (value : UInt8) (t : MachineState) : Prop where
  value : t.data.regs.rax.toUInt8 = value
  memory : ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p
  stack : t.data.regs.rsp.toBitVec = d.regs.rsp.toBitVec+8
  rbx : t.data.regs.rbx = d.regs.rbx
  rbp : t.data.regs.rbp = d.regs.rbp
  r12 : t.data.regs.r12 = d.regs.r12
  r13 : t.data.regs.r13 = d.regs.r13
  r14 : t.data.regs.r14 = d.regs.r14
  r15 : t.data.regs.r15 = d.regs.r15

theorem ByteReturn.ofWord (owned : BitVec 64 → Prop) {d : MachineData}
    {value : UInt64} {t : MachineState} (h : U8Result d value t) :
    ByteReturn owned d value.toUInt8 t := by
  rcases h with ⟨ha, hm, _, hs, hb, hp, h12, h13, h14, h15⟩
  refine ⟨?_, ?_, hs, hb, hp, h12, h13, h14, h15⟩
  · rw [ha]
  · intro p _
    rw [hm]

theorem ByteReturn.frame {owned : BitVec 64 → Prop} {d e : MachineData}
    {value : UInt8} {t : MachineState} (hf : WordFrame d e) (h : ByteReturn owned e value t) :
    ByteReturn owned d value t := by
  refine ⟨h.value, ?_, ?_, h.rbx.trans hf.rbx, h.rbp.trans hf.rbp,
    h.r12.trans hf.r12, h.r13.trans hf.r13, h.r14.trans hf.r14, h.r15.trans hf.r15⟩
  · intro p hp
    simpa only [hf.memory] using h.memory p hp
  · simpa only [hf.stack] using h.stack

theorem boolWord_byte (b : Bool) : b.toNat.toUInt64.toUInt8 = b.toNat.toUInt8 := by
  cases b <;> rfl

end Mochi.Machine.Mmap
