import MochiMmap.SliceFetch
import MochiMmap.Rel32
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem low_tag8_32 (a : UInt64) :
    (a.toBitVec.take 8 &&& 1#8) = 0#8 ↔ (a.toBitVec.take 32 &&& 1#32) = 0#32 := by
  have h8 : (a.toBitVec.take 8 &&& 1#8).toNat = a.toNat % 2 := by
    simp [BitVec.take,Nat.mod_mod_of_dvd]
  have h32 : (a.toBitVec.take 32 &&& 1#32).toNat = a.toNat % 2 := by
    simp [BitVec.take,Nat.mod_mod_of_dvd]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have he := congrArg BitVec.toNat h
    simpa only [h8,h32,BitVec.toNat_ofNat] using he
  · intro h
    apply BitVec.eq_of_toNat_eq
    have he := congrArg BitVec.toNat h
    simpa only [h8,h32,BitVec.toNat_ofNat] using he

theorem offsetWord_bits8 (a : UInt64) :
    ({ toBitVec := if (a.toBitVec.take 8 &&& 1#8) = 0#8 then 18446744073709551615#64
      else a.toBitVec >>> 1 } : UInt64) = offsetWord a := by
  simp only [low_tag8_32]
  exact offsetWord_bits a


theorem slice_entry_handoff (d : MachineData) (base entry : Int64) (map : UInt64)
    (a b c z : UInt8)
    (hc : BytesAt d.dmem base.toBitVec sliceEntryBytes)
    (ht : BytesAt d.dmem (base+55).toBitVec [0xe9,a,b,c,z])
    (target : entry = base+60+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 60 → base+.ofNat pc ≠ entry)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+7#64) 1 = some 254)
    (hmap : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+16#64) 8 = some map.toNat) :
    returnsWith fetchE entry
      (fun t => WordFrame d t.data ∧ t.data.regs.rdi = map ∧
        t.data.regs.rsi = offsetWord d.regs.rsi ∧ t.data.regs.rdx = offsetWord d.regs.rdx)
      20 ⟨d,base⟩ := by
  have h0 : base ≠ entry := by simpa using hs 0 (by decide)
  refine returnsWith_step h0 (by simpa using slice_fetch_0 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 4 (by decide)) (slice_fetch_4 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 7 (by decide)) (slice_fetch_7 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 14 (by decide)) (slice_fetch_14 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 17 (by decide)) (slice_fetch_17 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro shift_af
  refine returnsWith_step (hs 20 (by decide)) (slice_fetch_20 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, Reg64s.get_low_W8, Effects.All]
  intro test_af
  refine returnsWith_step (hs 22 (by decide)) (slice_fetch_22 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 25 (by decide)) (slice_fetch_25 base hc) ?_
  simp_mmap_at
  simp only [offsetWord_bits8]
  refine returnsWith_step (hs 29 (by decide)) (slice_fetch_29 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro shift_i_af
  refine returnsWith_step (hs 32 (by decide)) (slice_fetch_32 base hc) ?_
  simp_mmap_at
  intro and_af
  refine returnsWith_step (hs 35 (by decide)) (slice_fetch_35 base hc) ?_
  simp_mmap_at
  simp only [offsetWord_bits]
  refine returnsWith_step (hs 39 (by decide)) (slice_fetch_39 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine returnsWith_step (hs 43 (by decide)) (slice_fetch_43 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 45 (by decide)) (slice_fetch_45 base hc) ?_
  simp_mmap_at
  simp [hmap, Effects.All]
  refine returnsWith_step (hs 49 (by decide)) (slice_fetch_49 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 52 (by decide)) (slice_fetch_52 base hc) ?_
  simp_mmap_at
  have hjump : fetchE d.dmem (base+55) = some ⟨5, .branch none entry⟩ := by
    have h := rel32_jump_fetchE (base+55) a b c z ht
    simpa only [Int64.add_assoc, show (55+5 : Int64) = 60 by rfl, target] using h
  refine returnsWith_step (hs 55 (by decide)) hjump ?_
  simp_mmap_at
  simp only [returnsWith, ↓reduceIte]
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> rfl
  all_goals first | rfl | trivial

theorem model_entry_handoff (d : MachineData) (base entry : Int64) (map size : UInt64)
    (a b c z : UInt8)
    (hc : BytesAt d.dmem base.toBitVec modelEntryBytes)
    (ht : BytesAt d.dmem (base+20).toBitVec [0xe9,a,b,c,z])
    (target : entry = base+25+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 25 → base+.ofNat pc ≠ entry)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+7#64) 1 = some 254)
    (hmap : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+16#64) 8 = some map.toNat)
    (hsize : Mem.loadInt d.dmem (map.toBitVec+8#64) 8 = some size.toNat) :
    returnsWith fetchE entry
      (fun t => WordFrame d t.data ∧ t.data.regs.rdi = map ∧
        t.data.regs.rsi = 0 ∧ t.data.regs.rdx = size) 10 ⟨d,base⟩ := by
  have h0 : base ≠ entry := by simpa using hs 0 (by decide)
  refine returnsWith_step h0 (by simpa using model_fetch_0 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 4 (by decide)) (model_fetch_4 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine returnsWith_step (hs 8 (by decide)) (model_fetch_8 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 10 (by decide)) (model_fetch_10 base hc) ?_
  simp_mmap_at
  simp [hmap, Effects.All]
  refine returnsWith_step (hs 14 (by decide)) (model_fetch_14 base hc) ?_
  simp_mmap_at
  intro af
  refine returnsWith_step (hs 16 (by decide)) (model_fetch_16 base hc) ?_
  simp_mmap_at
  simp [hsize, Effects.All]
  have hjump : fetchE d.dmem (base+20) = some ⟨5, .branch none entry⟩ := by
    have h := rel32_jump_fetchE (base+20) a b c z ht
    simpa only [Int64.add_assoc, show (20+5 : Int64) = 25 by rfl, target] using h
  refine returnsWith_step (hs 20 (by decide)) hjump ?_
  simp_mmap_at
  simp only [returnsWith, ↓reduceIte]
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> rfl
  all_goals first | rfl | trivial

/-- The exported wrapper passes the exact offsets whose callee clamp selects
Mochi's original Lean slice, for every Nat offset and length. -/
theorem slice_entry_spec (m : Mochi.Disk.Mmap) (i n : Nat) (d : MachineData)
    (base entry : Int64) (map payload : UInt64) (a b c z : UInt8)
    (hc : BytesAt d.dmem base.toBitVec sliceEntryBytes)
    (ht : BytesAt d.dmem (base+55).toBitVec [0xe9,a,b,c,z])
    (target : entry = base+60+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 60 → base+.ofNat pc ≠ entry)
    (hm : Represents m d map payload) (hi : NatArgument i d.regs.rsi)
    (hn : NatArgument n d.regs.rdx) :
    returnsWith fetchE entry
      (fun t => WordFrame d t.data ∧ t.data.regs.rdi = map ∧
        t.data.regs.rsi = offsetWord d.regs.rsi ∧ t.data.regs.rdx = offsetWord d.regs.rdx ∧
        m.model.extract (minWord m.model.size.toUInt64 t.data.regs.rsi).toNat
          ((minWord m.model.size.toUInt64 t.data.regs.rsi).toNat+
            (minWord (m.model.size.toUInt64-minWord m.model.size.toUInt64 t.data.regs.rsi)
              t.data.regs.rdx).toNat) = m.slice i n) 20 ⟨d,base⟩ := by
  apply returnsWith_post_mono (h := slice_entry_handoff d base entry map a b c z hc ht target hs
    hm.2.tag hm.2.mapPointer)
  intro t hr
  refine ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,?_⟩
  rw [hr.2.2.1,hr.2.2.2]
  change m.model.extract (clampWords m.model.size.toUInt64 d.regs.rsi d.regs.rdx).1.toNat
    ((clampWords m.model.size.toUInt64 d.regs.rsi d.regs.rdx).1.toNat+
      (clampWords m.model.size.toUInt64 d.regs.rsi d.regs.rdx).2.toNat) = m.model.extract i (i+n)
  exact clamp_slice_eq m.model i n d.regs.rsi d.regs.rdx hm.1 hi hn

end Mochi.Machine.Mmap
