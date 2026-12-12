import MochiMmap.SliceBodyFetch
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The helper clamps its machine-word offsets, prepares the exact allocation
size and clears its byte-copy counter in eleven fetched instructions. -/
theorem slice_clamp_loaded (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ (e : MachineData) (pc : Nat), 13 ≤ pc → pc < 53 →
      BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes → execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hs : ∀ pc : Nat, 13 ≤ pc → pc < 53 → base+.ofNat pc ≠ stop)
    (hsize : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some size.toNat)
    (hbound : size.toNat < 2^63)
    (cont : ∀ e : MachineData,
      e.dmem = d.dmem → e.zmms = d.zmms → e.regs.rsp = d.regs.rsp →
      e.regs.r13 = d.regs.r13 → e.regs.r14 = d.regs.r14 → e.regs.r15 = d.regs.r15 →
      e.regs.rsi = minWord d.regs.rsi size →
      e.regs.r12 = minWord d.regs.rsi size →
      e.regs.rbp = minWord (size-minWord d.regs.rsi size) d.regs.rdx →
      e.regs.rdi = minWord (size-minWord d.regs.rsi size) d.regs.rdx+24 →
      e.regs.rbx.toBitVec.take 8 = 0#8 →
      runsWith execute stop post fuel ⟨e,base+53⟩) :
    runsWith execute stop post (fuel+11) ⟨d,base+13⟩ := by
  have hstart : minWord d.regs.rsi size ≤ size := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [minWord_toNat]
    exact Nat.min_le_right _ _
  have hlength : (minWord (size-minWord d.regs.rsi size) d.regs.rdx).toNat < 2^63 := by
    rw [minWord_toNat,UInt64.toNat_sub_of_le _ _ hstart]
    have hmin := Nat.min_le_left (size.toNat-(minWord d.regs.rsi size).toNat) d.regs.rdx.toNat
    omega
  have hno : (24+(minWord (size-minWord d.regs.rsi size) d.regs.rdx).toNat : Int) %
      18446744073709551616 = 24+(minWord (size-minWord d.regs.rsi size) d.regs.rdx).toNat := by
    apply Int.emod_eq_of_lt <;> omega
  refine runsWith_step (hcode _ 13 (by decide) (by decide) hc) (hs 13 (by decide) (by decide)) (slice_body_fetch_13 base hc) ?_
  simp_mmap_at
  simp [hsize,Effects.All]
  refine runsWith_step (hcode _ 17 (by decide) (by decide) hc) (hs 17 (by decide) (by decide)) (slice_body_fetch_17 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 20 (by decide) (by decide) hc) (hs 20 (by decide) (by decide)) (slice_body_fetch_20 base hc) ?_
  simp_mmap_at
  simp only [minWord_bits_a]
  refine runsWith_step (hcode _ 24 (by decide) (by decide) hc) (hs 24 (by decide) (by decide)) (slice_body_fetch_24 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 27 (by decide) (by decide) hc) (hs 27 (by decide) (by decide)) (slice_body_fetch_27 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 30 (by decide) (by decide) hc) (hs 30 (by decide) (by decide)) (slice_body_fetch_30 base hc) ?_
  simp_mmap_at
  simp only [minWord_sub_bits_a]
  refine runsWith_step (hcode _ 34 (by decide) (by decide) hc) (hs 34 (by decide) (by decide)) (slice_body_fetch_34 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 37 (by decide) (by decide) hc) (hs 37 (by decide) (by decide)) (slice_body_fetch_37 base hc) ?_
  simp_mmap_at
  simp only [hno,bne_self_eq_false]
  refine runsWith_step (hcode _ 41 (by decide) (by decide) hc) (hs 41 (by decide) (by decide)) (slice_body_fetch_41 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 47 (by decide) (by decide) hc) (hs 47 (by decide) (by decide)) (slice_body_fetch_47 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 50 (by decide) (by decide) hc) (hs 50 (by decide) (by decide)) (slice_body_fetch_50 base hc) ?_
  simp_mmap_at
  simp only [Reg64s.set_low_W8,Reg64s.set64]
  change runsWith execute stop post fuel ⟨_,base+53⟩
  apply cont
  all_goals first | rfl | exact UInt64.add_comm _ _ | exact BitVec.take_replaceLow_8 _ _

theorem slice_clamp_continue (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ (e : MachineData) (pc : Nat), 13 ≤ pc → pc < 53 →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hs : ∀ pc : Nat, 13 ≤ pc → pc < 53 → base+.ofNat pc ≠ stop)
    (hsize : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some size.toNat)
    (hbound : size.toNat < 2^63)
    (cont : ∀ e : MachineData,
      e.dmem = d.dmem → e.zmms = d.zmms → e.regs.rsp = d.regs.rsp →
      e.regs.r13 = d.regs.r13 → e.regs.r14 = d.regs.r14 → e.regs.r15 = d.regs.r15 →
      e.regs.rsi = minWord d.regs.rsi size →
      e.regs.r12 = minWord d.regs.rsi size →
      e.regs.rbp = minWord (size-minWord d.regs.rsi size) d.regs.rdx →
      e.regs.rdi = minWord (size-minWord d.regs.rsi size) d.regs.rdx+24 →
      e.regs.rbx.toBitVec.take 8 = 0#8 →
      runsWith execute stop post fuel ⟨e,base+53⟩) :
    runsWith execute stop post (fuel+11) ⟨d,base+13⟩ := by
  exact slice_clamp_loaded execute d base stop size fuel post
    (fun e pc hlo hhi _ => hcode e pc hlo hhi) hc hs hsize hbound cont

theorem minWord_comm (a b : UInt64) : minWord a b = minWord b a := by
  apply UInt64.toNat_inj.mp
  simp only [minWord_toNat,Nat.min_comm]

/-- The helper's two clamps select the existing Lean slice for every Nat input. -/
theorem slice_helper_clamp_eq (B : ByteArray) (i n : Nat) (a b : UInt64)
    (hsize : B.size < 2^63) (hi : NatArgument i a) (hn : NatArgument n b) :
    B.extract (minWord (offsetWord a) B.size.toUInt64).toNat
      ((minWord (offsetWord a) B.size.toUInt64).toNat +
        (minWord (B.size.toUInt64-minWord (offsetWord a) B.size.toUInt64) (offsetWord b)).toNat) =
      B.extract i (i+n) := by
  rw [minWord_comm (offsetWord a) B.size.toUInt64]
  exact clamp_slice_eq B i n a b hsize hi hn

end Mochi.Machine.Mmap
