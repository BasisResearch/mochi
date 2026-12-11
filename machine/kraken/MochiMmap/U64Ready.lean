import MochiMmap.U64Spec

namespace Mochi.Machine.Mmap

theorem before_offset (base : Int64) (k pc : Nat) (hk : k < 2^63) (hp : pc < k) :
    base + Int64.ofNat pc ≠ base + Int64.ofNat k := by
  intro h
  have hb := congrArg (fun z : Int64 => (z-base).toBitVec.toNat) h
  simp only [Int64.add_comm base, Int64.add_sub_cancel] at hb
  change pc % 2^64 = k % 2^64 at hb
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hb
  omega

theorem rdU64_bound (B : ByteArray) (i : Nat) : Mochi.Disk.rdU64 B i < 2^64 := by
  rw [←u64Ref_eq]
  unfold u64Ref
  split
  · decide
  · exact wordLoop_eight_bound B i

/-- Every valid eight-byte read reaches Nat conversion with the exact Lean word,
including words whose high bit is set. -/
theorem u64_word_refines (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hin : i + 8 ≤ m.model.size) :
    returnsWith fetchC (base + 106)
      (fun t => WordFrame d t.data ∧ t.data.regs.rdi.toNat = m.u64 i)
      120 ⟨d, base⟩ := by
  have hn : m.model.size.toUInt64.toNat = m.model.size := by
    have hsize := hm.1
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
  have hi : i < 2^63 := by have hsize := hm.1; omega
  apply u64_word_returns (map := map) (payload := payload) (size := m.model.size.toUInt64)
    (byte := fun k => m.model[k.toNat]?.getD 0) (i := i) (fuel := 0)
  · exact hc
  · intro pc hp
    exact before_offset base 106 pc (by decide) hp
  · exact hm.2
  · exact ha.odd8 hi
  · exact (ha.scalar hi).2
  · simpa only [hn] using hm.1
  · simpa only [hn] using hin
  · intro e hf hword
    simp only [returnsWith, ↓reduceIte]
    refine ⟨hf, ?_⟩
    have he := congrArg BitVec.toNat hword
    rw [wordBits_rdU64 m.model i hm.1 hin] at he
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (rdU64_bound m.model i), u64_body] using he

end Mochi.Machine.Mmap
