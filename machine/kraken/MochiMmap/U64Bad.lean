module

public import MochiMmap.U64

@[expose] public section
namespace Mochi.Machine.Mmap

/-- Scalar offsets rejected by either C bounds check return scalar Nat zero. -/
theorem u64_bad_returns_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hm : MapMemory d.dmem d.regs.rdi map payload size byte)
    (hodd : (d.regs.rsi.toBitVec.take 8 &&& 1#8) = 1#8)
    (hsize : size.toNat < 2^63)
    (hbad : size.toNat < 8 ∨ size.toNat - 8 < (d.regs.rsi.toBitVec >>> 1).toNat)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith execute stop (U8Result d 1) 40 ⟨d, base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have h4 := hs 4 (by decide)
  have h7 := hs 7 (by decide)
  have h11 := hs 11 (by decide)
  have h17 := hs 17 (by decide)
  have h21 := hs 21 (by decide)
  have h23 := hs 23 (by decide)
  have h27 := hs 27 (by decide)
  have h31 := hs 31 (by decide)
  have h35 := hs 35 (by decide)
  have h37 := hs 37 (by decide)
  have h40 := hs 40 (by decide)
  have h44 := hs 44 (by decide)
  have h47 := hs 47 (by decide)
  have h128 := hs 128 (by decide)
  have h133 := hs 133 (by decide)
  refine runsWith_step (hexec.start d) h0 (u64_fetch_0 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 4 (by decide)) h4 (u64_fetch_4 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 7 (by decide)) h7 (u64_fetch_7 base hc) ?_
  simp_mmap_at
  simp [hm.tag, Effects.All]
  refine runsWith_step (hexec.code _ 11 (by decide)) h11 (u64_fetch_11 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 17 (by decide)) h17 (u64_fetch_17 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, Reg64s.get_low_W8, hodd, Effects.All, StatusFlags.from_result]
  intro af
  refine runsWith_step (hexec.code _ 21 (by decide)) h21 (u64_fetch_21 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 23 (by decide)) h23 (u64_fetch_23 base hc) ?_
  simp_mmap_at
  simp [hm.mapPointer, Effects.All]
  refine runsWith_step (hexec.code _ 27 (by decide)) h27 (u64_fetch_27 base hc) ?_
  simp_mmap_at
  simp [hm.sizeWord, Effects.All]
  refine runsWith_step (hexec.code _ 31 (by decide)) h31 (u64_fetch_31 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 35 (by decide)) h35 (u64_fetch_35 base hc) ?_
  simp_mmap_at
  have hz : size.toBitVec - 7#64 = 0#64 ↔ size.toNat = 7 := by
    constructor
    · intro h
      have hh := congrArg (fun v : BitVec 64 => (v + 7#64).toNat) h
      simpa [BitVec.sub_add_cancel] using hh
    · intro h
      have hh : size.toBitVec = 7#64 := BitVec.eq_of_toNat_eq h
      simp [hh]
  split
  · simp only [Effects.All]
    refine runsWith_step (hexec.code _ 128 (by decide)) h128 (u64_fetch_128 base hc) ?_
    simp_mmap_at
    refine runsWith_step (hexec.code _ 133 (by decide)) h133 (u64_fetch_133 base hc) ?_
    simp_mmap_at
    simp [hret, Effects.All, runsWith, U8Result, BitVec.take]
  · rename_i hlong
    rw [hz] at hlong
    have hn8 : 8 ≤ size.toNat := by omega
    have hindex : size.toNat - 8 < d.regs.rsi.toNat >>> 1 := by
      rcases hbad with hb | hb
      · omega
      · simpa using hb
    simp only [Effects.All]
    refine runsWith_step (hexec.code _ 37 (by decide)) h37 (u64_fetch_37 base hc) ?_
    simp_mmap_at
    simp [-Bool.forall_bool, BitVec.take, Effects.All]
    intro shift_af
    refine runsWith_step (hexec.code _ 40 (by decide)) h40 (u64_fetch_40 base hc) ?_
    simp_mmap_at
    refine runsWith_step (hexec.code _ 44 (by decide)) h44 (u64_fetch_44 base hc) ?_
    simp_mmap_at
    refine runsWith_step (hexec.code _ 47 (by decide)) h47 (u64_fetch_47 base hc) ?_
    simp_mmap_at
    split
    · simp only [Effects.All]
      refine runsWith_step (hexec.code _ 128 (by decide)) h128 (u64_fetch_128 base hc) ?_
      simp_mmap_at
      refine runsWith_step (hexec.code _ 133 (by decide)) h133 (u64_fetch_133 base hc) ?_
      simp_mmap_at
      simp [hret, Effects.All, runsWith, U8Result, BitVec.take]
    · rename_i hcond
      exact False.elim (hcond (by omega))



theorem u64_bad_returns (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hm : MapMemory d.dmem d.regs.rdi map payload size byte)
    (hodd : (d.regs.rsi.toBitVec.take 8 &&& 1#8) = 1#8)
    (hsize : size.toNat < 2^63)
    (hbad : size.toNat < 8 ∨ size.toNat - 8 < (d.regs.rsi.toBitVec >>> 1).toNat)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchC stop (U8Result d 1) 40 ⟨d, base⟩ := by
  simpa only [runsWith_base] using
    u64_bad_returns_exec (stepWith fetchC) d base stop map payload size byte
      (U64Executor.base base) hc hs hm hodd hsize hbad hret

end Mochi.Machine.Mmap
