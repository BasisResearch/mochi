import MochiMmap.Stack
import MochiMmap.SliceCopyEngine
import MochiMmap.StoreByte
import MochiMmap.EqHeader

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- One saved-header copy iteration reads and writes the exact source byte,
then either repeats the loop or reaches the short return block. -/
theorem slice_copy_iteration (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (byte : UInt8) (oldByte : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (howned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → p ≠ d.regs.rcx.toBitVec+d.regs.rbx.toBitVec+24#64)
    (hs : ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] → base+.ofNat pc ≠ stop)
    (hhead : (d.regs.r12.toBitVec+d.regs.rbx.toBitVec).toNat < 16)
    (hread : Mem.loadInt d.dmem (d.regs.rdx.toBitVec+d.regs.rbx.toBitVec+16#64) 1 = some byte.toNat)
    (hwrite : Mem.loadInt d.dmem (d.regs.rcx.toBitVec+d.regs.rbx.toBitVec+24#64) 1 = some oldByte)
    (cont : ∀ e : MachineData,
      e.dmem = Mem.storeInt d.dmem (d.regs.rcx.toBitVec+d.regs.rbx.toBitVec+24#64) 1 byte.toBitVec.toInt →
      e.zmms = d.zmms →
      e.regs = { d.regs with rax := byte.toUInt64, rbx := d.regs.rbx+1, rsi := d.regs.r12+d.regs.rbx } →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel
        ⟨e,base+(if d.regs.rbp.toBitVec = d.regs.rbx.toBitVec+1 then 156 else 128)⟩) :
    runsWith execute stop post (fuel+8) ⟨d,base+128⟩ := by
  have hframe : ∀ p, owned p →
      (Mem.storeInt d.dmem (d.regs.rcx.toBitVec+d.regs.rbx.toBitVec+24#64) 1 byte.toBitVec.toInt).get? p =
        d.dmem.get? p := by
    intro p hp
    apply Mem.get?_storeInt_of_ne
    intro i hi
    have hz : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using hdisjoint p hp
  have hcAfter := bytesAt_frame hframe howned hc
  refine runsWith_step (hcode _ 128 (by decide) hc) (hs 128 (by decide)) (slice_copy_fetch_128 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 132 (by decide) hc) (hs 132 (by decide)) (slice_copy_fetch_132 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 136 (by decide) hc) (hs 136 (by decide)) (slice_copy_fetch_136 base hc) ?_
  simp_mmap_at
  have hno : ¬(15 ≤ (d.regs.r12.toNat+d.regs.rbx.toNat) % 18446744073709551616 ∧
      ¬d.regs.r12.toBitVec+d.regs.rbx.toBitVec-15#64 = 0#64) := by
    intro ⟨hge,hne⟩
    rw [bv_sub_zero_nat] at hne
    simp only [BitVec.toNat_add,UInt64.toNat_toBitVec,BitVec.toNat_ofNat] at hhead hne
    omega
  simp only [hno,↓reduceIte,Effects.All]
  refine runsWith_step (hcode _ 138 (by decide) hc) (hs 138 (by decide)) (slice_copy_fetch_138 base hc) ?_
  simp_mmap_at
  simp [hread,Effects.All]
  refine runsWith_step (hcode _ 143 (by decide) hc) (hs 143 (by decide)) (slice_copy_fetch_143 base hc) ?_
  simp_mmap_at
  have hlow : byte.toUInt64.toBitVec.take 8 = byte.toBitVec := by
    change (byte.toBitVec.setWidth 64).take 8 = byte.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.take,hi]
    omega
  simp only [Reg64s.get_low_W8,Reg64s.get64,hlow]
  simp [MachineData.store,hwrite,Effects.All]
  refine runsWith_step (hcode _ 147 (by decide) hcAfter) (hs 147 (by decide)) (slice_copy_fetch_147 base hcAfter) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 151 (by decide) hcAfter) (hs 151 (by decide)) (slice_copy_fetch_151 base hcAfter) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 154 (by decide) hcAfter) (hs 154 (by decide)) (slice_copy_fetch_154 base hcAfter) ?_
  simp_mmap_at
  have hend : d.regs.rbp.toBitVec-(1#64+d.regs.rbx.toBitVec) = 0#64 ↔
      d.regs.rbp.toBitVec = d.regs.rbx.toBitVec+1 := by
    rw [bv_sub_zero_nat]
    constructor
    · intro h
      exact (BitVec.eq_of_toNat_eq h).trans (BitVec.add_comm _ _)
    · intro h
      exact congrArg BitVec.toNat (h.trans (BitVec.add_comm _ _))
  simp only [hend]
  by_cases hlast : d.regs.rbp.toBitVec = d.regs.rbx.toBitVec+1
  · simp only [hlast,not_true_eq_false,not_false_eq_true,↓reduceIte,Effects.All,
      show (154+2:Int64)=156 by rfl]
    rw [show (156:Int64)=(if d.regs.rbp.toBitVec=d.regs.rbx.toBitVec+1 then 156 else 128) from (if_pos hlast).symm]
    apply cont
    · rfl
    · rfl
    · change { d.regs with rax := byte.toUInt64, rbx := 1+d.regs.rbx, rsi := d.regs.r12+d.regs.rbx } = _
      rw [UInt64.add_comm 1 d.regs.rbx]
    · exact hframe
  · simp only [hlast,not_true_eq_false,not_false_eq_true,↓reduceIte,Effects.All,
      show (154+2:Int64)=156 by rfl]
    rw [show (128:Int64)=(if d.regs.rbp.toBitVec=d.regs.rbx.toBitVec+1 then 156 else 128) from (if_neg hlast).symm]
    apply cont
    · rfl
    · rfl
    · change { d.regs with rax := byte.toUInt64, rbx := 1+d.regs.rbx, rsi := d.regs.r12+d.regs.rbx } = _
      rw [UInt64.add_comm 1 d.regs.rbx]
    · exact hframe

end Mochi.Machine.Mmap
