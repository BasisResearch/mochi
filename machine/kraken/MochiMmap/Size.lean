import MochiMmap.U8Spec

namespace Mochi.Machine.Mmap
open Encoding


theorem size_fetch_0 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m base = some ⟨4, .endbr64⟩ := by
  simpa using (fetch_of_loaded_at hc 0 (by decide) (by rfl))
theorem size_fetch_4 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 4) = some ⟨4, regular .W8 (.cmp (.mem (memory .rdi 7)) (immediate (-2)))⟩ := by
  exact fetch_of_loaded_at hc 4 (by decide) (by rfl)
theorem size_fetch_8 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 8) = some ⟨2, .branch (some .nz) (base + 32)⟩ := by
  apply fetch_of_loaded_at hc 8 (by decide)
  change some (⟨2, Kind.branch (some .nz) ((base + 8) + 2 + 22)⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem size_fetch_10 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 10) = some ⟨4, regular .W64 (.mov (reg .rax .W64) (.mem (memory .rdi 16)))⟩ := by
  exact fetch_of_loaded_at hc 10 (by decide) (by rfl)
theorem size_fetch_14 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 14) = some ⟨4, regular .W64 (.mov (reg .rdi .W64) (.mem (memory .rax 8)))⟩ := by
  exact fetch_of_loaded_at hc 14 (by decide) (by rfl)
theorem size_fetch_18 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 18) = some ⟨3, regular .W64 (.test (reg .rdi .W64) (operand .rdi .W64))⟩ := by
  exact fetch_of_loaded_at hc 18 (by decide) (by rfl)
theorem size_fetch_21 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 21) = some ⟨2, .branch (some .s) (base + 96)⟩ := by
  apply fetch_of_loaded_at hc 21 (by decide)
  change some (⟨2, Kind.branch (some .s) ((base + 21) + 2 + 73)⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem size_fetch_23 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 23) = some ⟨5, regular .W64 (.lea (.low .rax .W64) (indexed .rdi .rdi 1))⟩ := by
  exact fetch_of_loaded_at hc 23 (by decide) (by rfl)
theorem size_fetch_28 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec sizeBytes) :
    fetch m (base + 28) = some ⟨1, regular .W64 .ret⟩ := by
  exact fetch_of_loaded_at hc 28 (by decide) (by rfl)

theorem size_returns (d : MachineData) (base stop : Int64) (map size : UInt64)
    (hc : BytesAt d.dmem base.toBitVec sizeBytes) (hs : OutsideAt base stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7#64) 1 = some 254)
    (hp : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 16#64) 8 = some map.toNat)
    (hn : Mem.loadInt d.dmem (map.toBitVec + 8#64) 8 = some size.toNat)
    (hsize : size.toNat < 2^63)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (size + size + 1)) 16 ⟨d, base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have h4 := hs 4 (by decide)
  have h8 := hs 8 (by decide)
  have h10 := hs 10 (by decide)
  have h14 := hs 14 (by decide)
  have h18 := hs 18 (by decide)
  have h21 := hs 21 (by decide)
  have h23 := hs 23 (by decide)
  have h28 := hs 28 (by decide)
  refine returns_step h0 (size_fetch_0 base hc) ?_
  simp_mmap_at
  refine returns_step h4 (size_fetch_4 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine returns_step h8 (size_fetch_8 base hc) ?_
  simp_mmap_at
  refine returns_step h10 (size_fetch_10 base hc) ?_
  simp_mmap_at
  simp [hp, Effects.All]
  refine returns_step h14 (size_fetch_14 base hc) ?_
  simp_mmap_at
  simp [hn, Effects.All]
  refine returns_step h18 (size_fetch_18 base hc) ?_
  simp_mmap_at
  intro af
  refine returns_step h21 (size_fetch_21 base hc) ?_
  simp_mmap_at
  have hsign : size.toBitVec.msb = false := by
    simp [BitVec.msb_eq_decide, show ¬ 2^63 ≤ size.toNat by omega]
  simp only [hsign, Bool.false_eq_true, ↓reduceIte, Effects.All]
  refine returns_step h23 (size_fetch_23 base hc) ?_
  simp_mmap_at
  refine returns_step h28 (size_fetch_28 base hc) ?_
  simp_mmap_at
  simp [hret, Effects.All, returns, U8Result]


/-- The scalar result word represents the exact Lean natural number. -/
theorem boxed_size (n : Nat) (hn : n < 2^63) :
    NatArgument n (n.toUInt64 + n.toUInt64 + 1) := by
  have h64 : n < 2^64 := by omega
  have hsum : n + n < 2^64 := by omega
  have hsucc : n + n + 1 < 2^64 := by omega
  simp [NatArgument, hn, UInt64.toNat_add, Nat.toUInt64,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt hsucc]
  omega

/-- The size entry point returns the existing Lean body's value in the runtime's
scalar Nat representation. -/
theorem size_refines (m : Mochi.Disk.Mmap) (d : MachineData) (base stop : Int64)
    (map payload : UInt64) (hc : BytesAt d.dmem base.toBitVec sizeBytes)
    (hs : OutsideAt base stop) (hm : Represents m d map payload)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (m.size.toUInt64 + m.size.toUInt64 + 1)) 16 ⟨d, base⟩ := by
  have hmodelSize := hm.1
  have hword : m.model.size.toUInt64.toNat < 2^63 := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    exact hmodelSize
  exact size_returns d base stop map m.model.size.toUInt64 hc hs
    hm.2.tag hm.2.mapPointer hm.2.sizeWord hword hret

end Mochi.Machine.Mmap
