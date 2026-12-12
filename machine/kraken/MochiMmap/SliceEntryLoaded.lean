import MochiMmap.SliceEntry
import MochiMmap.SliceFetchF
import MochiMmap.Executor

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The exported slice wrapper composes its fetched argument conversion and
actual linked tail jump with a continuation at the private helper. -/
theorem slice_entry_loaded (execute : MachineState → Effects) (d : MachineData)
    (base entry stop : Int64) (map : UInt64) (a b c z : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc < 55 → BytesAt e.dmem base.toBitVec sliceEntryBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (htailCode : ∀ e : MachineData, BytesAt e.dmem (base+55).toBitVec [0xe9,a,b,c,z] →
      execute ⟨e,base+55⟩ = stepWith fetchF ⟨e,base+55⟩)
    (hc : BytesAt d.dmem base.toBitVec sliceEntryBytes)
    (ht : BytesAt d.dmem (base+55).toBitVec [0xe9,a,b,c,z])
    (target : entry = base+60+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 60 → base+.ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+7#64) 1 = some 254)
    (hmap : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+16#64) 8 = some map.toNat)
    (cont : ∀ e : MachineData, WordFrame d e → e.regs.rdi = map → e.regs.rsi = offsetWord d.regs.rsi → e.regs.rdx = offsetWord d.regs.rdx →
      runsWith execute stop post fuel ⟨e,entry⟩) :
    runsWith execute stop post (fuel+20) ⟨d,base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have hc0 : execute ⟨d,base⟩ = stepWith fetchF ⟨d,base⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  refine runsWith_step hc0 h0 (by simpa using slice_fetchF_0 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide)) (slice_fetchF_4 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 7 (by decide) hc) (hs 7 (by decide)) (slice_fetchF_7 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 14 (by decide) hc) (hs 14 (by decide)) (slice_fetchF_14 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 17 (by decide) hc) (hs 17 (by decide)) (slice_fetchF_17 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro shift_af
  refine runsWith_step (hcode _ 20 (by decide) hc) (hs 20 (by decide)) (slice_fetchF_20 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, Reg64s.get_low_W8, Effects.All]
  intro test_af
  refine runsWith_step (hcode _ 22 (by decide) hc) (hs 22 (by decide)) (slice_fetchF_22 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 25 (by decide) hc) (hs 25 (by decide)) (slice_fetchF_25 base hc) ?_
  simp_mmap_at
  simp only [offsetWord_bits8]
  refine runsWith_step (hcode _ 29 (by decide) hc) (hs 29 (by decide)) (slice_fetchF_29 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, BitVec.take, Effects.All]
  intro shift_i_af
  refine runsWith_step (hcode _ 32 (by decide) hc) (hs 32 (by decide)) (slice_fetchF_32 base hc) ?_
  simp_mmap_at
  intro and_af
  refine runsWith_step (hcode _ 35 (by decide) hc) (hs 35 (by decide)) (slice_fetchF_35 base hc) ?_
  simp_mmap_at
  simp only [offsetWord_bits]
  refine runsWith_step (hcode _ 39 (by decide) hc) (hs 39 (by decide)) (slice_fetchF_39 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hcode _ 43 (by decide) hc) (hs 43 (by decide)) (slice_fetchF_43 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 45 (by decide) hc) (hs 45 (by decide)) (slice_fetchF_45 base hc) ?_
  simp_mmap_at
  simp [hmap, Effects.All]
  refine runsWith_step (hcode _ 49 (by decide) hc) (hs 49 (by decide)) (slice_fetchF_49 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 52 (by decide) hc) (hs 52 (by decide)) (slice_fetchF_52 base hc) ?_
  simp_mmap_at
  have hjump : fetchF d.dmem (base+55) = some ⟨5, .branch none entry⟩ := by
    have h := rel32_jump_fetchF (base+55) a b c z ht
    simpa only [Int64.add_assoc, show (55+5 : Int64) = 60 by rfl, target] using h
  refine runsWith_step (htailCode _ ht) (hs 55 (by decide)) hjump ?_
  simp_mmap_at
  apply runsWith_fuel_mono (n := fuel) (by omega)
  apply cont
  · constructor <;> rfl
  all_goals first | rfl | trivial


/-- The exported model wrapper composes its fetched argument conversion and
actual linked tail jump with a continuation at the private helper. -/
theorem model_entry_loaded (execute : MachineState → Effects) (d : MachineData)
    (base entry stop : Int64) (map size : UInt64) (a b c z : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc < 20 → BytesAt e.dmem base.toBitVec modelEntryBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (htailCode : ∀ e : MachineData, BytesAt e.dmem (base+20).toBitVec [0xe9,a,b,c,z] →
      execute ⟨e,base+20⟩ = stepWith fetchF ⟨e,base+20⟩)
    (hc : BytesAt d.dmem base.toBitVec modelEntryBytes)
    (ht : BytesAt d.dmem (base+20).toBitVec [0xe9,a,b,c,z])
    (target : entry = base+25+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 25 → base+.ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+7#64) 1 = some 254)
    (hmap : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+16#64) 8 = some map.toNat)
    (hsize : Mem.loadInt d.dmem (map.toBitVec+8#64) 8 = some size.toNat)
    (cont : ∀ e : MachineData, WordFrame d e → e.regs.rdi = map → e.regs.rsi = 0 → e.regs.rdx = size →
      runsWith execute stop post fuel ⟨e,entry⟩) :
    runsWith execute stop post (fuel+10) ⟨d,base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have hc0 : execute ⟨d,base⟩ = stepWith fetchF ⟨d,base⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  refine runsWith_step hc0 h0 (by simpa using model_fetchF_0 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide)) (model_fetchF_4 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hcode _ 8 (by decide) hc) (hs 8 (by decide)) (model_fetchF_8 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 10 (by decide) hc) (hs 10 (by decide)) (model_fetchF_10 base hc) ?_
  simp_mmap_at
  simp [hmap, Effects.All]
  refine runsWith_step (hcode _ 14 (by decide) hc) (hs 14 (by decide)) (model_fetchF_14 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 16 (by decide) hc) (hs 16 (by decide)) (model_fetchF_16 base hc) ?_
  simp_mmap_at
  simp [hsize, Effects.All]
  have hjump : fetchF d.dmem (base+20) = some ⟨5, .branch none entry⟩ := by
    have h := rel32_jump_fetchF (base+20) a b c z ht
    simpa only [Int64.add_assoc, show (20+5 : Int64) = 25 by rfl, target] using h
  refine runsWith_step (htailCode _ ht) (hs 20 (by decide)) hjump ?_
  simp_mmap_at
  apply runsWith_fuel_mono (n := fuel) (by omega)
  apply cont
  · constructor <;> rfl
  all_goals first | rfl | trivial


end Mochi.Machine.Mmap
