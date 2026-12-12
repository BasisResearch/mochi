import MochiMmap.EqFalse
import MochiMmap.EqExecutor

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_header_iteration (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (left right : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base+.ofNat pc ≠ stop)
    (hhead : (d.regs.rax.toBitVec+d.regs.r8.toBitVec).toNat < 16)
    (hl : Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.rdx.toBitVec+16#64) 1 = some left.toNat)
    (hr : Mem.loadInt d.dmem (d.regs.r9.toBitVec+d.regs.rax.toBitVec+24#64) 1 = some right.toNat)
    (cont : ∀ e : MachineData, EqLoopFrame d e →
      e.regs.rax.toBitVec = (if left = right then d.regs.rax.toBitVec+1 else d.regs.rax.toBitVec) →
      e.regs.rdi.toBitVec = d.regs.rax.toBitVec+d.regs.r8.toBitVec →
      runsWith execute stop post fuel ⟨e,base+(if left ≠ right then 376 else
        if d.regs.rcx.toBitVec = d.regs.rax.toBitVec+1 then 179 else 144)⟩) :
    runsWith execute stop post (fuel+9) ⟨d,base+144⟩ := by
  refine runsWith_step (hexec.code _ 144 (by decide)) (hs 144 (by decide)) (eq_fetch_144 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 148 (by decide)) (hs 148 (by decide)) (eq_fetch_148 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 152 (by decide)) (hs 152 (by decide)) (eq_fetch_152 base hc) ?_
  simp_mmap_at
  have hbe : (d.regs.rax.toBitVec+d.regs.r8.toBitVec).toNat < 15 ∨
      d.regs.rax.toBitVec+d.regs.r8.toBitVec-15#64 = 0#64 := by
    rw [bv_sub_zero_nat]
    simp only [BitVec.toNat_ofNat] at *
    omega
  have hsmall : (d.regs.rax.toNat+d.regs.r8.toNat) % 18446744073709551616 < 15 ∨
      d.regs.rax.toBitVec+d.regs.r8.toBitVec-15#64 = 0#64 := by
    simpa only [BitVec.toNat_add, UInt64.toNat_toBitVec] using hbe
  have hno : ¬(15 ≤ (d.regs.rax.toNat+d.regs.r8.toNat) % 18446744073709551616 ∧
      ¬d.regs.rax.toBitVec+d.regs.r8.toBitVec-15#64 = 0#64) := by
    intro ⟨hge,hne⟩
    rcases hsmall with hlt | he
    · omega
    · exact hne he
  simp only [hno, ↓reduceIte, Effects.All]
  refine runsWith_step (hexec.code _ 154 (by decide)) (hs 154 (by decide)) (eq_fetch_154 base hc) ?_
  simp_mmap_at
  simp [hl, Effects.All]
  refine runsWith_step (hexec.code _ 159 (by decide)) (hs 159 (by decide)) (eq_fetch_159 base hc) ?_
  simp_mmap_at
  simp [hr, Effects.All]
  refine runsWith_step (hexec.code _ 164 (by decide)) (hs 164 (by decide)) (eq_fetch_164 base hc) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8, Reg64s.get64]
  have hlow : left.toUInt64.toBitVec.take 8 = left.toBitVec := by
    change (left.toBitVec.setWidth 64).take 8 = left.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.take, hi]
    omega
  have heq : right.toBitVec-left.toBitVec = 0#8 ↔ left = right := by
    rw [bv_sub_zero_nat]
    simp only [UInt8.toNat_toBitVec]
    exact ⟨fun h => UInt8.toNat_inj.mp h.symm, fun h => congrArg UInt8.toNat h.symm⟩
  simp only [hlow, heq]
  by_cases hbytes : left = right
  · simp only [hbytes, ↓reduceIte, Effects.All]
    refine runsWith_step (hexec.code _ 170 (by decide)) (hs 170 (by decide)) (eq_fetch_170 base hc) ?_
    simp_mmap_at
    refine runsWith_step (hexec.code _ 174 (by decide)) (hs 174 (by decide)) (eq_fetch_174 base hc) ?_
    simp_mmap_at
    refine runsWith_step (hexec.code _ 177 (by decide)) (hs 177 (by decide)) (eq_fetch_177 base hc) ?_
    simp_mmap_at
    have hend : d.regs.rcx.toBitVec-(1#64+d.regs.rax.toBitVec) = 0#64 ↔
        d.regs.rcx.toBitVec = d.regs.rax.toBitVec+1 := by
      rw [bv_sub_zero_nat]
      constructor
      · intro h
        exact (BitVec.eq_of_toNat_eq h).trans (BitVec.add_comm _ _)
      · intro h
        exact congrArg BitVec.toNat (h.trans (BitVec.add_comm _ _))
    simp only [hend]
    split <;> rename_i hlast
    all_goals
      simp only [Effects.All, show (177+2 : Int64) = 179 by rfl]
      first
      | rw [show (179 : Int64) = (if left ≠ right then 376 else
          if d.regs.rcx.toBitVec = d.regs.rax.toBitVec+1 then 179 else 144) by simp only [ne_eq, hbytes, not_true_eq_false, ↓reduceIte, hlast]]
      | rw [show (144 : Int64) = (if left ≠ right then 376 else
          if d.regs.rcx.toBitVec = d.regs.rax.toBitVec+1 then 179 else 144) by simp only [ne_eq, hbytes, not_true_eq_false, ↓reduceIte, hlast]]
      apply cont
      · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
      · simp [hbytes, BitVec.add_comm]
      · rfl
  · simp only [hbytes, ↓reduceIte, Effects.All]
    apply runsWith_fuel_mono (n := fuel) (by omega)
    rw [show (376 : Int64) = (if left ≠ right then 376 else
      if d.regs.rcx.toBitVec = d.regs.rax.toBitVec+1 then 179 else 144) by simp [hbytes]]
    apply cont
    · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
    · simp [hbytes]
    · rfl

/-- Once the current byte lies past the saved header, control reaches the
payload-comparison block with its exact absolute byte offset. -/
theorem eq_payload_entry (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base+.ofNat pc ≠ stop)
    (hhead : 16 ≤ (d.regs.rax.toBitVec+d.regs.r8.toBitVec).toNat)
    (cont : ∀ e : MachineData, EqLoopFrame d e → e.regs.rax = d.regs.rax →
      e.regs.rdi.toBitVec = d.regs.rax.toBitVec+d.regs.r8.toBitVec →
      runsWith execute stop post fuel ⟨e,base+192⟩) :
    runsWith execute stop post (fuel+3) ⟨d,base+144⟩ := by
  refine runsWith_step (hexec.code _ 144 (by decide)) (hs 144 (by decide)) (eq_fetch_144 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 148 (by decide)) (hs 148 (by decide)) (eq_fetch_148 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 152 (by decide)) (hs 152 (by decide)) (eq_fetch_152 base hc) ?_
  simp_mmap_at
  have hge : 15 ≤ (d.regs.rax.toNat+d.regs.r8.toNat) % 18446744073709551616 := by
    simp only [BitVec.toNat_add, UInt64.toNat_toBitVec] at hhead
    omega
  have hne : ¬d.regs.rax.toBitVec+d.regs.r8.toBitVec-15#64 = 0#64 := by
    rw [bv_sub_zero_nat]
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [hge, hne, not_false_eq_true, and_self, ↓reduceIte, Effects.All]
  apply cont
  · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · rfl
  · rfl

end Mochi.Machine.Mmap
