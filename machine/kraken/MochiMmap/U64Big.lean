import MochiMmap.U64Ready
import MochiMmap.Rel32

namespace Mochi.Machine.Mmap
set_option maxHeartbeats 200000

/-- The bytes at the tail block encode the linked runtime target. -/
theorem u64_runtime_fetch {mem : DataMem} (base runtime : Int64) (a b c e : UInt8)
    (ht : BytesAt mem (base + 324).toBitVec [0xe9,a,b,c,e])
    (target : runtime = base + 329 + rel32Offset a b c e) :
    fetchC mem (base + 324) = some ⟨5, .branch none runtime⟩ := by
  have hr := rel32_fetch (base + 324) a b c e ht
  change fetchC mem (base + 324) = some ⟨5,
    .branch none (((base + 324) + 5) + rel32Offset a b c e)⟩ at hr
  have hpc : ((base + 324) + 5) + rel32Offset a b c e = runtime := by
    have ha : (base + 324) + 5 = base + 329 := by rw [Int64.add_assoc]; rfl
    rw [ha]
    exact target.symm
  rw [hpc] at hr
  exact hr

/-- The high-word path hands its original argument and stack to the runtime
through the actual relocated near jump. -/
theorem u64_big_tail (d : MachineData) (base runtime : Int64)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hfetch : fetchC d.dmem (base + 324) = some ⟨5, .branch none runtime⟩)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ runtime)
    (h324 : base + 324 ≠ runtime) (hv : 2^63 ≤ d.regs.rdi.toNat) :
    returnsWith fetchC runtime
      (fun t => WordFrame d t.data ∧ t.data.regs.rdi = d.regs.rdi)
      3 ⟨d, base + 106⟩ := by
  refine returnsWith_step (hs 106 (by decide)) (u64_fetch_106 base hc) ?_
  simp_mmap_at
  intro af
  refine returnsWith_step (hs 109 (by decide)) (u64_fetch_109 base hc) ?_
  simp_mmap_at
  have hsign : d.regs.rdi.toBitVec.msb = true := by
    simp [BitVec.msb_eq_decide, hv]
  simp only [hsign, ↓reduceIte, Effects.All]
  refine returnsWith_step h324 hfetch ?_
  simp_mmap_at
  simp only [returnsWith, ↓reduceIte]
  exact ⟨by constructor <;> rfl, trivial⟩

/-- Every high-bit-set word reaches the linked Nat-conversion routine with the
exact existing Lean value and the caller's original stack and frame. -/
theorem u64_big_refines (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base runtime : Int64) (map payload : UInt64) (a b c e : UInt8)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (ht : BytesAt d.dmem (base + 324).toBitVec [0xe9,a,b,c,e])
    (target : runtime = base + 329 + rel32Offset a b c e)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ runtime)
    (h324 : base + 324 ≠ runtime)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hv : 2^63 ≤ m.u64 i) :
    returnsWith fetchC runtime
      (fun t => WordFrame d t.data ∧ t.data.regs.rdi.toNat = m.u64 i)
      123 ⟨d, base⟩ := by
  have hin : i + 8 ≤ m.model.size := by
    apply Classical.byContradiction
    intro hn
    have hz : m.u64 i = 0 := by simp [u64_body, Mochi.Disk.rdU64, hn]
    omega
  have hn : m.model.size.toUInt64.toNat = m.model.size := by
    have hsize := hm.1
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
  have hi : i < 2^63 := by have hsize := hm.1; omega
  apply u64_word_returns (map := map) (payload := payload) (size := m.model.size.toUInt64)
    (byte := fun k => m.model[k.toNat]?.getD 0) (i := i) (fuel := 3)
  · exact hc
  · intro pc hp
    exact hs pc (by omega)
  · exact hm.2
  · exact ha.odd8 hi
  · exact (ha.scalar hi).2
  · simpa only [hn] using hm.1
  · simpa only [hn] using hin
  · intro f hf hword
    have he : f.regs.rdi.toNat = m.u64 i := by
      have hx := congrArg BitVec.toNat hword
      rw [wordBits_rdU64 m.model i hm.1 hin] at hx
      simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (rdU64_bound m.model i), u64_body] using hx
    have hcode : BytesAt f.dmem base.toBitVec u64Bytes := by simpa only [hf.memory] using hc
    have htail : BytesAt f.dmem (base+324).toBitVec [0xe9,a,b,c,e] := by
      simpa only [hf.memory] using ht
    have hfetch := u64_runtime_fetch base runtime a b c e htail target
    apply returnsWith_post_mono (h := u64_big_tail f base runtime hcode hfetch hs h324 (by omega))
    intro t ht
    exact ⟨hf.trans ht.1, by simpa only [ht.2] using he⟩

end Mochi.Machine.Mmap
