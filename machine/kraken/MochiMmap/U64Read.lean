module

public import MochiMmap.U64Loop

@[expose] public section
namespace Mochi.Machine.Mmap

/-- An in-bounds scalar offset reaches the conversion block with the assembled
word, retaining the original memory and System V frame. -/
theorem u64_word_returns_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8) (i fuel : Nat) (post : MachineState → Prop)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 106 → base + .ofNat pc ≠ stop)
    (hm : MapMemory d.dmem d.regs.rdi map payload size byte)
    (hodd : (d.regs.rsi.toBitVec.take 8 &&& 1#8) = 1#8)
    (hi : (d.regs.rsi.toBitVec >>> 1).toNat = i)
    (hsize : size.toNat < 2^63) (hin : i + 8 ≤ size.toNat)
    (cont : ∀ e : MachineData, WordFrame d e →
      e.regs.rdi.toBitVec = wordBits byte i 8 0 →
      runsWith execute stop post fuel ⟨e, base + 106⟩) :
    runsWith execute stop post (fuel + 120) ⟨d, base⟩ := by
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
  · rename_i hshort
    rw [hz] at hshort
    have hindex : d.regs.rsi.toNat >>> 1 = i := hi
    exact False.elim (by omega)
  · simp only [Effects.All]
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
    · rename_i hbad
      have hindex : d.regs.rsi.toNat >>> 1 = i := hi
      exact False.elim (by omega)
    · simp only [Effects.All]
      refine runsWith_step (hexec.code _ 49 (by decide)) (hs 49 (by decide)) (u64_fetch_49 base hc) ?_
      simp_mmap_at
      refine runsWith_step (hexec.code _ 53 (by decide)) (hs 53 (by decide)) (u64_fetch_53 base hc) ?_
      simp_mmap_at
      intro xor_af
      refine runsWith_step (hexec.code _ 55 (by decide)) (hs 55 (by decide)) (u64_fetch_55 base hc) ?_
      simp_mmap_at
      apply runsWith_fuel_mono (n := fuel + 96) (by omega)
      apply u64_word_loop_exec (execute := execute) (hexec := hexec) (n := 7) (map := map) (payload := payload) (size := size)
        (byte := byte) (i := i)
      · exact hc
      · exact hs
      · rfl
      · exact hi
      · change (d.regs.rsi >>> 1 + 7).toNat = i + 7
        simp only [UInt64.toNat_add]
        change (d.regs.rsi.toNat >>> 1 + 7) % 2^64 = i + 7
        have hindex : d.regs.rsi.toNat >>> 1 = i := hi
        rw [hindex, Nat.mod_eq_of_lt (by omega)]
      · omega
      · exact hm.payloadPointer
      · intro k hk
        exact ⟨hm.header k hk, hm.payloadByte k hk⟩
      · intro e hf hval
        apply cont e
        · exact ⟨hf.memory, hf.vectors, hf.stack, hf.rbx, hf.rbp,
            hf.r12, hf.r13, hf.r14, hf.r15⟩
        · exact hval

theorem u64_word_returns (d : MachineData) (base stop : Int64) (map payload size : UInt64)
    (byte : BitVec 64 → UInt8) (i fuel : Nat) (post : MachineState → Prop)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 106 → base + .ofNat pc ≠ stop)
    (hm : MapMemory d.dmem d.regs.rdi map payload size byte)
    (hodd : (d.regs.rsi.toBitVec.take 8 &&& 1#8) = 1#8)
    (hi : (d.regs.rsi.toBitVec >>> 1).toNat = i)
    (hsize : size.toNat < 2^63) (hin : i + 8 ≤ size.toNat)
    (cont : ∀ e : MachineData, WordFrame d e →
      e.regs.rdi.toBitVec = wordBits byte i 8 0 →
      returnsWith fetchC stop post fuel ⟨e, base + 106⟩) :
    returnsWith fetchC stop post (fuel + 120) ⟨d, base⟩ := by
  simpa only [runsWith_base] using
    u64_word_returns_exec (stepWith fetchC) d base stop map payload size byte i fuel post
      (U64Executor.base base) hc hs hm hodd hi hsize hin
      (fun e hf hv => by simpa only [runsWith_base] using cont e hf hv)


end Mochi.Machine.Mmap
