import MochiMread.FillLoops

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- The seven real entry instructions select the scalar or vector body from
the unsigned input count and retain the complete input memory and ABI frame. -/
theorem fill_nonempty_entry_with_decrement (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop)
    (decrement : UInt64) (value : data.regs.rdx+18446744073709551615=decrement)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,10,16,20,24] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rdx.toNat)
    (short : data.regs.rdx.toNat ≤ 31 → ∀ current : MachineData,
      current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := current.regs.rax,rcx := data.regs.rdx} →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+198⟩)
    (long : 32 ≤ data.regs.rdx.toNat → ∀ current : MachineData,
      current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := current.regs.rax,rcx := data.regs.rdx} →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+30⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+7) ⟨data,base⟩ := by
  refine runsWith_step (by simpa using fill_scalar_at data base 0 code (by decide) (by decide) (by decide))
    (by simpa using outside 0 (by decide)) (by simpa using reader_memset_scalar_fetch_0 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 4 code (by decide) (by decide) (by decide))
    (outside 4 (by decide)) (reader_memset_scalar_fetch_4 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 7 code (by decide) (by decide) (by decide))
    (outside 7 (by decide)) (reader_memset_scalar_fetch_7 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_step (fill_scalar_at _ base 10 code (by decide) (by decide) (by decide))
    (outside 10 (by decide)) (reader_memset_scalar_fetch_10 base code) ?_
  simp_mmap_at
  have nonzero : data.regs.rdx.toBitVec ≠ 0#64 := by
    intro zero
    have value := congrArg BitVec.toNat zero
    change data.regs.rdx.toNat=0 at value
    omega
  simp only [nonzero,↓reduceIte,Effects.All]
  refine runsWith_step (fill_scalar_at _ base 16 code (by decide) (by decide) (by decide))
    (outside 16 (by decide)) (reader_memset_scalar_fetch_16 base code) ?_
  simp_mmap_at
  rw [value]
  refine runsWith_step (fill_scalar_at _ base 20 code (by decide) (by decide) (by decide))
    (outside 20 (by decide)) (reader_memset_scalar_fetch_20 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 24 code (by decide) (by decide) (by decide))
    (outside 24 (by decide)) (reader_memset_scalar_fetch_24 base code) ?_
  simp_mmap_at
  have decrementNat : decrement.toNat=data.regs.rdx.toNat-1 := by
    rw [←value,UInt64.toNat_add,show (18446744073709551615 : UInt64).toNat=18446744073709551615 by rfl]
    have bound : data.regs.rdx.toNat < 2^64 := data.regs.rdx.toBitVec.isLt
    omega
  have equal : decrement.toBitVec-30#64=0#64 ↔ decrement.toNat=30 := by
    rw [bv_sub_zero_nat]
    rfl
  simp only [equal,decrementNat]
  by_cases small : data.regs.rdx.toNat ≤ 31
  · have guard : data.regs.rdx.toNat-1 < 30 ∨ data.regs.rdx.toNat-1=30 := by omega
    simp only [guard,↓reduceIte,Effects.All]
    apply short small
    · rfl
    · rfl
    · rfl
  · have guard : ¬(data.regs.rdx.toNat-1 < 30 ∨ data.regs.rdx.toNat-1=30) := by omega
    simp only [guard,↓reduceIte,Effects.All,show (24+6 : Int64)=30 by rfl]
    apply long (by omega)
    · rfl
    · rfl
    · rfl

theorem fill_nonempty_entry (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,10,16,20,24] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rdx.toNat)
    (short : data.regs.rdx.toNat ≤ 31 → ∀ current : MachineData,
      current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := current.regs.rax,rcx := data.regs.rdx} →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+198⟩)
    (long : 32 ≤ data.regs.rdx.toNat → ∀ current : MachineData,
      current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := current.regs.rax,rcx := data.regs.rdx} →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+30⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+7) ⟨data,base⟩  := by
  exact fill_nonempty_entry_with_decrement data base stop fuel post
    (data.regs.rdx+18446744073709551615) rfl code outside positive short long

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- The actual mixed engine also covers the empty count, including its return. -/
theorem fill_empty_runs (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,10,194,197] → base+.ofNat offset ≠ stop)
    (empty : data.regs.rdx=0)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (stepFillUsing fetchFillScalar) stop
      (MemcpyReturn owned data (fun _ => data.regs.rsi.toUInt8)) 6 ⟨data,base⟩ := by
  refine runsWith_step (by simpa using fill_scalar_at data base 0 code (by decide) (by decide) (by decide))
    (by simpa using outside 0 (by decide)) (by simpa using reader_memset_scalar_fetch_0 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 4 code (by decide) (by decide) (by decide))
    (outside 4 (by decide)) (reader_memset_scalar_fetch_4 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 7 code (by decide) (by decide) (by decide))
    (outside 7 (by decide)) (reader_memset_scalar_fetch_7 base code) ?_
  simp_mmap_at
  simp only [empty]
  intro auxiliaryFlag
  refine runsWith_step (fill_scalar_at _ base 10 code (by decide) (by decide) (by decide))
    (outside 10 (by decide)) (reader_memset_scalar_fetch_10 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 194 code (by decide) (by decide) (by decide))
    (outside 194 (by decide)) (reader_memset_scalar_fetch_194 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 197 code (by decide) (by decide) (by decide))
    (outside 197 (by decide)) (reader_memset_scalar_fetch_197 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith]
  refine ⟨rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro index member
    simp only [empty,show (0 : UInt64).toNat=0 by rfl] at member
    omega
  · intro address member
    rfl

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_short_prefix (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [198,200] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 0} →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+106⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+2) ⟨data,base+198⟩ := by
  refine runsWith_step (fill_scalar_at data base 198 code (by decide) (by decide) (by decide))
    (outside 198 (by decide)) (reader_memset_scalar_fetch_198 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_step (fill_scalar_at _ base 200 code (by decide) (by decide) (by decide))
    (outside 200 (by decide)) (reader_memset_scalar_fetch_200 base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · rfl

theorem fill_return (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [194,197] → base+.ofNat offset ≠ stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (stepFillUsing fetchFillScalar) stop (U8Result data data.regs.rdi) 2 ⟨data,base+194⟩ := by
  refine runsWith_step (fill_scalar_at data base 194 code (by decide) (by decide) (by decide))
    (outside 194 (by decide)) (reader_memset_scalar_fetch_194 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 197 code (by decide) (by decide) (by decide))
    (outside 197 (by decide)) (reader_memset_scalar_fetch_197 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

end Mochi.Machine.Mread
