import MochiMmap.AllocAbiProof
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap

/-- A supplied allocator effects tree composes with a concrete CALL in any
engine that provides the stated code and runtime dispatch at those two PCs. -/
theorem alloc_abi_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c f : UInt8) (oldCallSlot : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,f])
    (ht : entry = pc+5+rel32Offset a b c f)
    (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (cont : ∀ t : MachineState, t.pc = pc+5 → AllocAbiReturn owned (nearCallData d (pc+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c f oldCallSlot (fuel+1) post
    hcode hc ht hsCall hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturnPC⟩ := nearCallData_returnPC d (pc+5)
  have hcall := hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign hword hreturnPC
  apply effects_all_mono _ _ _ ?_ hcall
  intro t ht
  exact cont t ht.1 ht.2

end Mochi.Machine.Mmap
