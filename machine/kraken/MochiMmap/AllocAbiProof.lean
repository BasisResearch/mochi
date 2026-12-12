import MochiMmap.AllocAbiRuntime

namespace Mochi.Machine.Mmap

/-- The aligned, stack-preserving ABI contract implies the existing raw one. -/
theorem AllocAbiContract.to_base {owned : BitVec 64 → Prop} {available : MachineData → Prop}
    {entry : Int64} {runtime : MachineState → Effects}
    (h : AllocAbiContract owned available entry runtime) : AllocContract owned available entry runtime := by
  intro d ret word havailable halign hword hreturn
  have hcall := h d ret word havailable halign hword hreturn
  apply effects_all_mono _ _ _ ?_ hcall
  intro t ht
  exact ⟨ht.1,ht.2.toAllocReturn⟩

/-- Every returned aligned pointer has the object-pointer tag bit. -/
theorem AllocAbiReturn.object_word {owned : BitVec 64 → Prop} {d : MachineData} {t : MachineState}
    (h : AllocAbiReturn owned d t) : t.data.regs.rax.toNat % 2 = 0 := by
  have hmod := Nat.mod_mod_of_dvd t.data.regs.rax.toNat (by decide : 2 ∣ 8)
  rw [h.aligned] at hmod
  simpa only [Nat.zero_mod] using hmod.symm

end Mochi.Machine.Mmap
