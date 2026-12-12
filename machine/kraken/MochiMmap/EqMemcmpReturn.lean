import MochiMmap.MemcmpRuntime
import MochiMmap.EqReturn

namespace Mochi.Machine.Mmap

/-- Compose libc's frame with the suffix's return frame and release the shim's
forty-byte reservation above libc's pushed return address. -/
theorem MemcmpReturn.finish {owned : BitVec 64 → Prop} {d r : MachineData}
    {same : Prop} {value : UInt8} {t : MachineState} {pc : Int64}
    (h : MemcmpReturn owned d same ⟨r,pc⟩)
    (ht : ByteReturn owned { r with regs := { r.regs with rsp := r.regs.rsp+40 } } value t) :
    ByteReturn owned { d with regs := { d.regs with rsp := d.regs.rsp+48 } } value t := by
  refine ⟨ht.value, ?_, ?_, ht.rbx.trans h.rbx, ht.rbp.trans h.rbp,
    ht.r12.trans h.r12, ht.r13.trans h.r13, ht.r14.trans h.r14, ht.r15.trans h.r15⟩
  · intro p hp
    exact (ht.memory p hp).trans (h.memory p hp)
  · have hs : r.regs.rsp.toBitVec = d.regs.rsp.toBitVec+8 := h.stack
    simpa [UInt64.toBitVec_add, hs, BitVec.add_assoc] using ht.stack

theorem eq_memcmp_suffix (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (d r : MachineData) (base stop : Int64) (same : Prop) [Decidable same]
    (hexec : EqExecutor execute base)
    (h : MemcmpReturn owned d same ⟨r,base+216⟩)
    (hc : BytesAt r.dmem (base+216).toBitVec eqSuffixBytes)
    (hs : ∀ pc : Nat, 216 ≤ pc → pc < 226 → base+.ofNat pc ≠ stop)
    (hret : Mem.loadInt r.dmem (r.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (ByteReturn owned { d with regs := { d.regs with rsp := d.regs.rsp+48 } }
        (decide same).toNat.toUInt8) 8 ⟨r,base+216⟩ := by
  apply runsWith_post_mono (h := eq_suffix_returns_exec execute owned r base stop hexec hc hs hret)
  intro t ht
  have hv : (if r.regs.rax.toBitVec.take 32 = 0#32 then (1 : UInt8) else 0) =
      (decide same).toNat.toUInt8 := by
    by_cases hp : same
    · simp [h.zero.mpr hp, hp]
    · have hz : ¬r.regs.rax.toBitVec.take 32 = 0#32 := fun hz => hp (h.zero.mp hz)
      simp [hz, hp]
  rw [hv] at ht
  exact MemcmpReturn.finish (by exact h) ht

end Mochi.Machine.Mmap
