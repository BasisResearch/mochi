import MochiMmap.AllocRuntime
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The real allocation CALL and supplied Lean allocator summary reach header
initialization with a fresh complete block and the saved caller frame. -/
theorem slice_alloc_continue (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (base entry stop : Int64)
    (a b c f : UInt8) (oldCallSlot : Int) (fuel : Nat) (post : MachineState → Prop)
    (hc : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,f])
    (ht : entry = base+58+rel32Offset a b c f)
    (hcallPC : base+53 ≠ entry) (hsCall : base+53 ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (base+58)))
    (halign : (nearCallData d (base+58)).regs.rsp.toNat % 16 = 8)
    (hcontract : AllocContract owned available entry runtime)
    (cont : ∀ t : MachineState, t.pc = base+58 → AllocReturn owned (nearCallData d (base+58)) t →
      runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop post fuel t) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop post (fuel+2) ⟨d,base+53⟩ := by
  have hfirst : d.dmem.get? (base+53).toBitVec = some 0xe8 := by
    simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
  have hscalar : stepLegacyVectorUsing fetchF ⟨d,base+53⟩ = stepWith fetchF ⟨d,base+53⟩ := by
    generalize hpc : base+53 = pc at hfirst ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,pc⟩ 0xe8 hfirst
      (by decide) (by decide) (by decide) (by decide)
  have hdispatch : runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime ⟨d,base+53⟩ =
      stepWith fetchF ⟨d,base+53⟩ := by
    rw [runtimeEngine_code _ entry runtime ⟨d,base+53⟩ hcallPC]
    exact hscalar
  refine near_call_continue (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    d (base+53) entry stop a b c f oldCallSlot (fuel+1) post hdispatch hc ?_ hsCall hslot ?_
  · simpa only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] using ht
  · simp only [Int64.add_assoc,show (53+5:Int64)=58 by rfl]
    apply runsWith_summary hsEntry
    rw [runtimeEngine_call _ entry runtime ⟨nearCallData d (base+58),entry⟩ rfl]
    obtain ⟨word,hword,hreturnPC⟩ := nearCallData_returnPC d (base+58)
    have hcall := hcontract (nearCallData d (base+58)) (base+58) word havailable halign hword hreturnPC
    apply effects_all_mono _ _ _ ?_ hcall
    intro t ht
    exact cont t ht.1 ht.2

end Mochi.Machine.Mmap
