import MochiMmap.MemcpyRuntime

namespace Mochi.Machine.Mmap

/-- A complete supplied libc effects tree composes with the remaining compiled
program at its exact saved return PC. -/
theorem memcpy_summary (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (entry ret stop : Int64)
    (word : Int) (source : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hentry : entry ≠ stop) (havailable : available d) (halign : d.regs.rsp.toNat % 16 = 8)
    (hword : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word)
    (hreturnPC : BitVec.ofInt 64 word = ret.toBitVec)
    (hread : ∀ j, j < d.regs.rdx.toNat → Mem.loadInt d.dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (source j).toNat)
    (hwrite : ∀ j, j < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some old)
    (hseparate : ∀ i, i < d.regs.rdx.toNat → ∀ j, j < d.regs.rdx.toNat →
      d.regs.rsi.toBitVec+BitVec.ofNat 64 i ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hprotected : ∀ p, owned p → ∀ j, j < d.regs.rdx.toNat →
      p ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hcontract : MemcpyContract owned available entry runtime)
    (cont : ∀ t : MachineState, t.pc = ret → MemcpyReturn owned d source t →
      runsWith (runtimeEngine execute entry runtime) stop post fuel t) :
    runsWith (runtimeEngine execute entry runtime) stop post (fuel+1) ⟨d,entry⟩ := by
  apply runsWith_summary hentry
  rw [runtimeEngine_call execute entry runtime ⟨d,entry⟩ rfl]
  have hcall := hcontract d ret word source havailable halign hword hreturnPC
    hread hwrite hseparate hprotected
  apply effects_all_mono _ _ _ ?_ hcall
  intro t ht
  exact cont t ht.1 ht.2

end Mochi.Machine.Mmap
