import MochiMmap.EqExecutor
import MochiMmap.Clamp
import MochiMmap.EqFetch
import MochiMmap.U64Ready

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem bv_sub_zero_nat {w : Nat} (a b : BitVec w) :
    a-b = 0#w ↔ a.toNat = b.toNat := by
  constructor
  · intro h
    have he := congrArg (fun v : BitVec w => v+b) h
    have hab : a = b := by simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using he
    exact congrArg BitVec.toNat hab
  · intro h
    have he := BitVec.eq_of_toNat_eq h
    simp [he]

theorem minWord_asm_be (a b : UInt64) :
    (if a.toNat < b.toNat ∨ a.toBitVec-b.toBitVec = 0#64 then a else b) = minWord a b := by
  unfold minWord
  simp only [bv_sub_zero_nat, UInt64.toNat_toBitVec]
  have hc : (a.toNat < b.toNat ∨ a.toNat = b.toNat) ↔ a.toNat ≤ b.toNat := by omega
  simp only [hc]

theorem minWord_asm_a (a b : UInt64) :
    (if ¬(a.toNat < b.toNat ∨ a.toBitVec-b.toBitVec = 0#64) then b else a) = minWord a b := by
  unfold minWord
  simp only [bv_sub_zero_nat, UInt64.toNat_toBitVec]
  have hc : (a.toNat < b.toNat ∨ a.toNat = b.toNat) ↔ a.toNat ≤ b.toNat := by omega
  simp only [hc]
  split <;> simp_all

theorem uint64_ite (p : Prop) [Decidable p] (a b : UInt64) :
    ({ toBitVec := if p then a.toBitVec else b.toBitVec } : UInt64) =
      (if p then a else b) := by
  split <;> rfl

theorem offsetWord_bits (a : UInt64) :
    ({ toBitVec := if (a.toBitVec.take 32 &&& 1#32) = 0#32
      then 18446744073709551615#64 else a.toBitVec >>> 1 } : UInt64) = offsetWord a := by
  unfold offsetWord
  split <;> rfl

theorem minWord_bits_be (a b : UInt64) :
    ({ toBitVec := if a.toNat < b.toNat ∨ a.toBitVec-b.toBitVec = 0#64
      then a.toBitVec else b.toBitVec } : UInt64) = minWord a b := by
  exact (uint64_ite _ a b).trans (minWord_asm_be a b)

theorem minWord_bits_a (a b : UInt64) :
    ({ toBitVec := if b.toNat ≤ a.toNat ∧ ¬a.toBitVec-b.toBitVec = 0#64
      then b.toBitVec else a.toBitVec } : UInt64) = minWord a b := by
  apply (uint64_ite _ b a).trans
  simpa only [not_or, Nat.not_lt] using minWord_asm_a a b

theorem minWord_sub_bits_a (a start b : UInt64) :
    ({ toBitVec := if b.toNat ≤ (18446744073709551616-start.toNat+a.toNat) % 18446744073709551616 ∧
        ¬a.toBitVec-start.toBitVec-b.toBitVec = 0#64
      then b.toBitVec else a.toBitVec-start.toBitVec } : UInt64) = minWord (a-start) b := by
  simpa only [UInt64.toNat_sub, UInt64.toBitVec_sub] using minWord_bits_a (a-start) b

structure EqClampResult (d : MachineData) (map size : UInt64) (t : MachineState) : Prop where
  frame : WordFrame { d with regs := { d.regs with rsp := d.regs.rsp-40 } } t.data
  array : t.data.regs.r9 = d.regs.rcx
  mapPointer : t.data.regs.r10 = map
  start : t.data.regs.r8 = (clampWords size d.regs.rsi d.regs.rdx).1
  length : t.data.regs.rcx = (clampWords size d.regs.rsi d.regs.rdx).2

theorem eq_clamp_continue_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64) (map size : UInt64)
    (fuel : Nat) (post : MachineState → Prop)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 90 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+7#64) 1 = some 254)
    (hp : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+16#64) 8 = some map.toNat)
    (hn : Mem.loadInt d.dmem (map.toBitVec+8#64) 8 = some size.toNat)
    (cont : ∀ e : MachineData, EqClampResult d map size ⟨e,base+90⟩ →
      runsWith execute stop post fuel ⟨e,base+90⟩) :
    runsWith execute stop post (fuel+24) ⟨d,base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step (by simpa using hexec.code d 0 (by decide)) h0 (eq_fetch_0 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 4 (by decide)) (hs 4 (by decide)) (eq_fetch_4 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 8 (by decide)) (hs 8 (by decide)) (eq_fetch_8 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 11 (by decide)) (hs 11 (by decide)) (eq_fetch_11 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 14 (by decide)) (hs 14 (by decide)) (eq_fetch_14 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 17 (by decide)) (hs 17 (by decide)) (eq_fetch_17 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 20 (by decide)) (hs 20 (by decide)) (eq_fetch_20 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hexec.code _ 24 (by decide)) (hs 24 (by decide)) (eq_fetch_24 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 30 (by decide)) (hs 30 (by decide)) (eq_fetch_30 base hc) ?_
  simp_mmap_at
  simp [hp, Effects.All]
  refine runsWith_step (hexec.code _ 34 (by decide)) (hs 34 (by decide)) (eq_fetch_34 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 37 (by decide)) (hs 37 (by decide)) (eq_fetch_37 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 44 (by decide)) (hs 44 (by decide)) (eq_fetch_44 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro af44
  refine runsWith_step (hexec.code _ 47 (by decide)) (hs 47 (by decide)) (eq_fetch_47 base hc) ?_
  simp_mmap_at
  intro af47
  refine runsWith_step (hexec.code _ 51 (by decide)) (hs 51 (by decide)) (eq_fetch_51 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 54 (by decide)) (hs 54 (by decide)) (eq_fetch_54 base hc) ?_
  simp_mmap_at
  simp only [offsetWord_bits]
  refine runsWith_step (hexec.code _ 58 (by decide)) (hs 58 (by decide)) (eq_fetch_58 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro af58
  refine runsWith_step (hexec.code _ 61 (by decide)) (hs 61 (by decide)) (eq_fetch_61 base hc) ?_
  simp_mmap_at
  intro af61
  refine runsWith_step (hexec.code _ 65 (by decide)) (hs 65 (by decide)) (eq_fetch_65 base hc) ?_
  simp_mmap_at
  simp [hn, Effects.All]
  refine runsWith_step (hexec.code _ 69 (by decide)) (hs 69 (by decide)) (eq_fetch_69 base hc) ?_
  simp_mmap_at
  simp only [offsetWord_bits]
  refine runsWith_step (hexec.code _ 73 (by decide)) (hs 73 (by decide)) (eq_fetch_73 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 76 (by decide)) (hs 76 (by decide)) (eq_fetch_76 base hc) ?_
  simp_mmap_at
  simp only [minWord_bits_be]
  refine runsWith_step (hexec.code _ 80 (by decide)) (hs 80 (by decide)) (eq_fetch_80 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 83 (by decide)) (hs 83 (by decide)) (eq_fetch_83 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 86 (by decide)) (hs 86 (by decide)) (eq_fetch_86 base hc) ?_
  simp_mmap_at
  simp only [minWord_sub_bits_a]
  change runsWith execute stop post fuel ⟨_,base+90⟩
  apply cont
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  constructor <;> rfl

theorem eq_clamp_continue (d : MachineData) (base stop : Int64) (map size : UInt64)
    (fuel : Nat) (post : MachineState → Prop)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 90 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+7#64) 1 = some 254)
    (hp : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+16#64) 8 = some map.toNat)
    (hn : Mem.loadInt d.dmem (map.toBitVec+8#64) 8 = some size.toNat)
    (cont : ∀ e : MachineData, EqClampResult d map size ⟨e,base+90⟩ →
      returnsWith fetchD stop post fuel ⟨e,base+90⟩) :
    returnsWith fetchD stop post (fuel+24) ⟨d,base⟩ := by
  simpa only [runsWith_base] using
    eq_clamp_continue_exec (stepWith fetchD) d base stop map size fuel post (EqExecutor.base base) hc hs htag hp hn
      (fun e he => by simpa only [runsWith_base] using cont e he)


theorem eq_clamp_returns (d : MachineData) (base : Int64) (map size : UInt64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+7#64) 1 = some 254)
    (hp : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+16#64) 8 = some map.toNat)
    (hn : Mem.loadInt d.dmem (map.toBitVec+8#64) 8 = some size.toNat) :
    returnsWith fetchD (base+90) (EqClampResult d map size) 32 ⟨d,base⟩ := by
  apply eq_clamp_continue (d := d) (base := base) (stop := base+90)
    (map := map) (size := size) (fuel := 8) (post := EqClampResult d map size) hc
  · intro pc hp
    exact before_offset base 90 pc (by decide) hp
  · exact htag
  · exact hp
  · exact hn
  · intro e he
    simpa only [returnsWith, ↓reduceIte] using he


/-- The compiled clamp selects the exact existing Lean slice for all Nat offsets
and lengths, retaining the array pointer and map representation. -/
theorem eq_clamp_refines (m : Mochi.Disk.Mmap) (i n : Nat) (d : MachineData)
    (base : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hm : Represents m d map payload) (hi : NatArgument i d.regs.rsi)
    (hn : NatArgument n d.regs.rdx) :
    returnsWith fetchD (base+90)
      (fun t => EqClampResult d map m.model.size.toUInt64 t ∧
        t.data.regs.r8.toNat = min i m.model.size ∧
        t.data.regs.rcx.toNat = min n (m.model.size - min i m.model.size) ∧
        m.model.extract t.data.regs.r8.toNat (t.data.regs.r8.toNat+t.data.regs.rcx.toNat) =
          m.slice i n) 32 ⟨d,base⟩ := by
  have hsize : m.model.size.toUInt64.toNat = m.model.size := by
    have hs := hm.1
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
  have hmath := clampWords_toNat m.model.size.toUInt64 d.regs.rsi d.regs.rdx i n
    (by simpa only [hsize] using hm.1) hi hn
  rw [hsize] at hmath
  apply returnsWith_post_mono (h := eq_clamp_returns d base map m.model.size.toUInt64 hc
    hm.2.tag hm.2.mapPointer hm.2.sizeWord)
  intro t ht
  refine ⟨ht, ?_, ?_, ?_⟩
  · rw [ht.start]
    exact hmath.1
  · rw [ht.length]
    exact hmath.2
  · rw [ht.start, ht.length]
    exact clamp_slice_eq m.model i n d.regs.rsi d.regs.rdx hm.1 hi hn

end Mochi.Machine.Mmap
