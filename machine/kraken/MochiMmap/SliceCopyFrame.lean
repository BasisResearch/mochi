import MochiMmap.Stack

namespace Mochi.Machine.Mmap

/-- Copy-loop state preserves every GPR except the value, counter and offset
scratch registers, together with vectors and the selected caller bytes. -/
structure SliceCopyFrame (owned : BitVec 64 → Prop) (d e : MachineData) : Prop where
  registers : { e.regs with rax := d.regs.rax, rbx := d.regs.rbx, rsi := d.regs.rsi } = d.regs
  vectors : e.zmms = d.zmms
  memory : ∀ p, owned p → e.dmem.get? p = d.dmem.get? p

theorem SliceCopyFrame.trans {owned : BitVec 64 → Prop} {d e f : MachineData}
    (h : SliceCopyFrame owned d e) (k : SliceCopyFrame owned e f) : SliceCopyFrame owned d f := by
  refine ⟨?_,k.vectors.trans h.vectors,fun p hp => (k.memory p hp).trans (h.memory p hp)⟩
  exact (congrArg (fun regs : Reg64s =>
    { regs with rax := d.regs.rax, rbx := d.regs.rbx, rsi := d.regs.rsi }) k.registers).trans h.registers

theorem SliceCopyFrame.reg {owned : BitVec 64 → Prop} {d e : MachineData}
    (h : SliceCopyFrame owned d e) (reg : Reg64) (hr : reg ∉ [.rax,.rbx,.rsi]) :
    e.regs.get64 reg = d.regs.get64 reg := by
  have hh := congrArg (fun regs : Reg64s => regs.get64 reg) h.registers
  cases reg <;> simp_all [Reg64s.get64]

theorem SliceCopyFrame.of_step {owned : BitVec 64 → Prop} {d e : MachineData}
    (value counter offset : UInt64)
    (hr : e.regs = { d.regs with rax := value, rbx := counter, rsi := offset })
    (hv : e.zmms = d.zmms) (hm : ∀ p, owned p → e.dmem.get? p = d.dmem.get? p) :
    SliceCopyFrame owned d e := by
  refine ⟨?_,hv,hm⟩
  rw [hr]

end Mochi.Machine.Mmap
