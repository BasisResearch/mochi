import MochiMmap.StoreWord
import MochiMmap.RipCode

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The actual global publication instruction writes the complete class
pointer and preserves the selected disjoint caller and continuation bytes. -/
theorem init_store_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (d : MachineData) (pc slot stop : Int64) (a b c z : UInt8) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0x48,0x89,0x05,a,b,c,z])
    (ht : slot = pc+7+rel32Offset a b c z) (hs : pc ≠ stop)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8 = some old)
    (hseparate : ∀ p, owned p → ∀ j, j < 8 → p ≠ slot.toBitVec+BitVec.ofNat 64 j)
    (cont : ∀ e : MachineData,
      e.dmem = Mem.storeInt d.dmem slot.toBitVec 8 d.regs.rax.toBitVec.toInt →
      e.regs = d.regs → e.zmms = d.zmms →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      Mem.loadInt e.dmem slot.toBitVec 8 = some d.regs.rax.toNat →
      runsWith execute stop post fuel ⟨e,pc+7⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  have ha : @AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩ d.regs
      ⟨pc,pc+.ofNat 7⟩ = slot.toBitVec := by
    rw [rip_address]
    simpa only [show (.ofNat 7 : Int64)=7 by rfl] using congrArg Int64.toBitVec ht.symm
  refine runsWith_step hcode hs (rip_mov_rax_fetch pc a b c z hc) ?_
  simp only [Encoding.plain]
  rw [mov64_rax_all_ram d pc 7 _ slot.toBitVec old _ ha hslot]
  change runsWith execute stop post fuel ⟨_,pc+7⟩
  apply cont
  · rfl
  · rfl
  · rfl
  · intro p hp
    exact Mem.get?_storeInt_of_ne d.dmem slot.toBitVec p 8 _ (hseparate p hp)
  · simpa only [UInt64.toNat_toBitVec] using load_stored_u64 d.dmem slot.toBitVec d.regs.rax.toBitVec

end Mochi.Machine.Mmap
