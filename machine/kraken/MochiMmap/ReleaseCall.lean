import MochiMmap.ReleaseRuntime
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- An actual free tail jump retains the original caller return word and
pointer argument, then returns with the supplied allocator release effect. -/
theorem free_tail_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (freed : UInt64 → MachineState → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (word : Int)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨d,entry⟩ = runtime ⟨d,entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe9,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ stop) (hsEntry : entry ≠ stop)
    (havailable : available d) (halign : d.regs.rsp.toNat % 16 = 8)
    (hword : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word)
    (hreturn : BitVec.ofInt 64 word = stop.toBitVec)
    (hcontract : FreeContract owned available freed entry runtime) :
    runsWith execute stop
      (fun t => ByteReturn owned d t.data.regs.rax.toUInt8 t ∧ freed d.regs.rdi t)
      2 ⟨d,pc⟩ := by
  have hjump : fetchF d.dmem pc = some ⟨5,.branch none entry⟩ := by
    simpa only [←ht] using rel32_jump_fetchF pc a b c z hc
  refine runsWith_step hcode hs hjump ?_
  simp_mmap_at
  apply runsWith_summary hsEntry
  rw [hruntime]
  apply effects_all_mono _ _ _ ?_ (hcontract d stop word havailable halign hword hreturn)
  intro t htResult
  simp only [runsWith,htResult.1,↓reduceIte]
  exact htResult.2

/-- The actual munmap CALL and complete supplied runtime effects revoke every
represented mapped byte and preserve the selected caller/spill resources. -/
theorem munmap_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hprotected : ∀ p, owned p → ∀ j, j < d.regs.rsi.toNat →
      p ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hcontract : MunmapContract owned available entry runtime)
    (cont : ∀ t : MachineState, t.pc = pc+5 →
      ByteReturn owned (nearCallData d (pc+5)) t.data.regs.rax.toUInt8 t →
      (∀ j, j < d.regs.rsi.toNat → t.data.dmem.get? (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) = none) →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c z oldCall (fuel+1) post
    hcode hc ht hs hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturn⟩ := nearCallData_returnPC d (pc+5)
  apply effects_all_mono _ _ _ ?_
    (hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign hword hreturn hprotected)
  intro t htResult
  exact cont t htResult.1 htResult.2.1 htResult.2.2

end Mochi.Machine.Mmap
