import MochiMmap.MemcpyRuntime

namespace Mochi.Machine.Mmap

/-- Restoring RCX from the spill preserves the copied suffix and libc frame. -/
theorem MemcpyReturn.rcx_frame {owned : BitVec 64 → Prop} {d r e : MachineData}
    {source : Nat → UInt8} {pc nextPC : Int64} (value : UInt64)
    (h : MemcpyReturn owned d source ⟨r,pc⟩)
    (hm : e.dmem = r.dmem) (hr : e.regs = { r.regs with rcx := value }) :
    MemcpyReturn owned d source ⟨e,nextPC⟩ := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hr] using h.result
  · simpa only [hm] using h.copied
  · simpa only [hm] using h.memory
  · simpa only [hr] using h.stack
  · simpa only [hr] using h.rbx
  · simpa only [hr] using h.rbp
  · simpa only [hr] using h.r12
  · simpa only [hr] using h.r13
  · simpa only [hr] using h.r14
  · simpa only [hr] using h.r15

end Mochi.Machine.Mmap
