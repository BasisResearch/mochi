import MochiMmap.SliceCopyIteration

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Once the saved-header range is exhausted, the real three-instruction
guard transfers control to the payload block with the absolute offset. -/
theorem slice_copy_payload_entry (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hs : ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] → base+.ofNat pc ≠ stop)
    (hhead : 16 ≤ (d.regs.r12.toBitVec+d.regs.rbx.toBitVec).toNat)
    (cont : ∀ e : MachineData, e.regs = { d.regs with rsi := d.regs.r12+d.regs.rbx } →
      e.dmem = d.dmem → e.zmms = d.zmms →
      runsWith execute stop post fuel ⟨e,base+176⟩) :
    runsWith execute stop post (fuel+3) ⟨d,base+128⟩ := by
  refine runsWith_step (hcode _ 128 (by decide) hc) (hs 128 (by decide)) (slice_copy_fetch_128 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 132 (by decide) hc) (hs 132 (by decide)) (slice_copy_fetch_132 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 136 (by decide) hc) (hs 136 (by decide)) (slice_copy_fetch_136 base hc) ?_
  simp_mmap_at
  have hge : 15 ≤ (d.regs.r12.toNat+d.regs.rbx.toNat) % 18446744073709551616 := by
    simp only [BitVec.toNat_add,UInt64.toNat_toBitVec] at hhead
    omega
  have hne : ¬d.regs.r12.toBitVec+d.regs.rbx.toBitVec-15#64 = 0#64 := by
    rw [bv_sub_zero_nat]
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [hge,hne,not_false_eq_true,and_self,↓reduceIte,Effects.All]
  apply cont
  all_goals rfl

end Mochi.Machine.Mmap
