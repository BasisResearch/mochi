import MochiMread.FillEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_tail_first (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (byte : UInt8) (remainder : UInt64) (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ index, index < readerMemsetBytes.length →
      owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → address ≠ data.regs.rdi.toBitVec+data.regs.rax.toBitVec)
    (outside : ∀ offset : Nat, offset ∈ [106,109,113,117,120,123,126] → base+.ofNat offset ≠ stop)
    (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (computed : (~~~data.regs.rax)+data.regs.rcx=remainder)
    (slot : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1 byte.toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rax+1,rdx := remainder} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat then 194 else 128)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+7) ⟨data,base+106⟩ := by
  have frame : ∀ address, owned address →
      (Mem.storeInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1 byte.toBitVec.toInt).get? address=
        data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index small
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using disjoint address member
  have codeAfter := bytesAt_frame frame codeOwned code
  refine runsWith_step (fill_scalar_at data base 106 code (by decide) (by decide) (by decide))
    (outside 106 (by decide)) (reader_memset_scalar_fetch_106 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 109 code (by decide) (by decide) (by decide))
    (outside 109 (by decide)) (reader_memset_scalar_fetch_109 base code) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,low,MachineData.store,Width.bytes,slot,Effects.All]
  refine runsWith_step (fill_scalar_at _ base 113 codeAfter (by decide) (by decide) (by decide))
    (outside 113 (by decide)) (reader_memset_scalar_fetch_113 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 117 codeAfter (by decide) (by decide) (by decide))
    (outside 117 (by decide)) (reader_memset_scalar_fetch_117 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 120 codeAfter (by decide) (by decide) (by decide))
    (outside 120 (by decide)) (reader_memset_scalar_fetch_120 base codeAfter) ?_
  simp_mmap_at
  rw [UInt64.add_comm data.regs.rcx (~~~data.regs.rax),computed]
  refine runsWith_step (fill_scalar_at _ base 123 codeAfter (by decide) (by decide) (by decide))
    (outside 123 (by decide)) (reader_memset_scalar_fetch_123 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 126 codeAfter (by decide) (by decide) (by decide))
    (outside 126 (by decide)) (reader_memset_scalar_fetch_126 base codeAfter) ?_
  simp_mmap_at
  have comparison : (1+data.regs.rax.toNat)%18446744073709551616=(data.regs.rax+1).toNat := by
    simp [UInt64.toNat_add,Nat.add_comm]
  rw [comparison]
  by_cases done : data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat
  · have guard : ¬(data.regs.rax+1).toNat < data.regs.rcx.toNat := by omega
    simp only [guard,done,↓reduceIte,Effects.All]
    rw [show (194 : Int64)=(if data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat then 194 else 128)
      from (ite_eq_left done).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rax := 1+data.regs.rax,rdx := remainder}=_
      rw [UInt64.add_comm 1 data.regs.rax]
    · exact frame
  · have guard : (data.regs.rax+1).toNat < data.regs.rcx.toNat := by omega
    simp only [guard,done,↓reduceIte,Effects.All,show (126+2 : Int64)=128 by rfl]
    rw [show (128 : Int64)=(if data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat then 194 else 128)
      from (ite_eq_right done).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rax := 1+data.regs.rax,rdx := remainder}=_
      rw [UInt64.add_comm 1 data.regs.rax]
    · exact frame

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The emitted mask clears exactly the five low bits of the count. -/
theorem fill_align_shift (word : BitVec 64) :
    word &&& 18446744073709551584#64=(word >>> 5) <<< 5 := by
  have mask : (18446744073709551584#64)=(BitVec.allOnes 64 <<< 5) := by decide
  rw [mask]
  apply BitVec.eq_of_getLsbD_eq
  intro index small
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ushiftRight,small,decide_true,Bool.true_and]
  by_cases low : index < 5
  · simp only [low,decide_true,Bool.not_true,Bool.false_and,Bool.and_false]
  · have subBound : index-5 < 64 := by omega
    have position : 5+(index-5)=index := by omega
    simp only [low,decide_false,Bool.not_false,subBound,decide_true,position,
      Bool.true_and,Bool.and_true]

theorem fill_align_value (word : BitVec 64) :
    (word &&& 18446744073709551584#64).toNat=word.toNat/32*32 := by
  rw [fill_align_shift,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change (word.toNat/32*32)%2^64=word.toNat/32*32
  apply Nat.mod_eq_of_lt
  have quotientBound := Nat.div_mul_le_self word.toNat 32
  have wordBound := word.isLt
  omega

/-- The complement and addition in the scalar tail compute the bytes left
following its first store, with no unsigned wrap in the resulting remainder. -/
theorem fill_tail_remaining (index count : BitVec 64) (inside : index.toNat < count.toNat) :
    (~~~index+count).toNat=count.toNat-index.toNat-1 := by
  rw [BitVec.toNat_add,BitVec.toNat_not]
  have indexBound := index.isLt
  have countBound := count.isLt
  omega

/-- The tail's 32-bit AND preserves the parity of the remaining byte count. -/
theorem fill_tail_parity (index count : BitVec 64) (inside : index.toNat < count.toNat) :
    (((~~~index+count).take 32) &&& 1#32).toNat=(count.toNat-index.toNat-1)%2 := by
  simp only [BitVec.toNat_and,BitVec.take,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,show (1#32).toNat=1 by rfl,Nat.and_one_is_mod]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32),fill_tail_remaining index count inside]

theorem fill_ymm0_set (data : MachineData) (word : BitVec 256) :
    (data.setAvxReg (.ymm .mm0) word).zmms.get (.ymm .mm0)=word := by
  apply BitVec.eq_of_getLsbD_eq
  intro index small
  change index < 256 at small
  simp [MachineData.setAvxReg,RegZmms.set,RegZmms.set512,RegZmms.get,RegZmms.get512,
    AvxReg.base,BitVec.take,small,show index < 512 by omega]

theorem fill_move_low_byte (data : MachineData) :
    ((data.setAvxReg (.xmm .mm0) ((data.regs.rsi.toBitVec.take 32).setWidth 128)).zmms.get
      (.xmm .mm0)).take 8=data.regs.rsi.toBitVec.take 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro index small
  simp [MachineData.setAvxReg,RegZmms.set,RegZmms.set512,RegZmms.get,RegZmms.get512,
    AvxReg.base,BitVec.take,small,show index < 32 by omega,
    show index < 128 by omega,show index < 512 by omega]

/-- The low-byte TEST selects the odd 32-byte block using the original word. -/
theorem fill_block_parity (word : BitVec 64) :
    (word.take 8 &&& 32#8)=0#8 ↔ word.toNat/32%2=0 := by
  have mask : (32#8)=BitVec.twoPow 8 5 := by decide
  rw [mask,BitVec.and_twoPow]
  have low : (word.take 8).getLsbD 5=word.getLsbD 5 := by
    simp [BitVec.take]
  rw [low,←BitVec.testBit_toNat]
  simp only [Nat.testBit,Nat.one_and_eq_mod_two,Nat.shiftRight_eq_div_pow,
    show 2^5=32 by rfl]
  by_cases even : word.toNat/32%2=0
  · simp [even]
  · have odd : word.toNat/32%2=1 := by omega
    simp [odd,show BitVec.twoPow 8 5 ≠ 0#8 by decide]

theorem fill_and_one_value (word : UInt64) :
    UInt64.ofBitVec (((word.toBitVec.take 32) &&& 1#32).setWidth 64)=
      (word.toNat%2).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofBitVec,BitVec.toNat_setWidth,BitVec.toNat_and,
    BitVec.take,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,UInt64.toNat_toBitVec,
    show (1#32).toNat=1 by rfl,Nat.and_one_is_mod]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32)]
  rfl

theorem fill_and_one_zero (word : UInt64) :
    ((word.toBitVec.take 32) &&& 1#32)=0#32 ↔ word.toNat%2=0 := by
  have value : ((word.toBitVec.take 32) &&& 1#32).toNat=word.toNat%2 := by
    simp only [BitVec.toNat_and,BitVec.take,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
      UInt64.toNat_toBitVec,show (1#32).toNat=1 by rfl,Nat.and_one_is_mod]
    exact Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32)
  constructor
  · intro zero
    simpa only [zero,BitVec.toNat_zero] using value.symm
  · intro zero
    apply BitVec.eq_of_toNat_eq
    rw [value,zero]
    rfl

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_tail_parity_dispatch (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [128,131] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := (data.regs.rdx.toNat%2).toUInt64} →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if data.regs.rdx.toNat%2=0 then 176 else 133)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+2) ⟨data,base+128⟩ := by
  have nativeMask : UInt64.ofBitVec ((data.regs.rdx.toBitVec.take 32).setWidth 64) &&& (1 : UInt64)=
      (data.regs.rdx.toNat%2).toUInt64 := by
    calc
      _ = UInt64.ofBitVec (((data.regs.rdx.toBitVec.take 32) &&& 1#32).setWidth 64) := by
        apply UInt64.toBitVec_inj.mp
        change ((data.regs.rdx.toBitVec.take 32).setWidth 64 &&& 1#64)=_
        rw [BitVec.setWidth_and]
        rfl
      _ = _ := fill_and_one_value data.regs.rdx
  refine runsWith_step (fill_scalar_at data base 128 code (by decide) (by decide) (by decide))
    (outside 128 (by decide)) (reader_memset_scalar_fetch_128 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_step (fill_scalar_at _ base 131 code (by decide) (by decide) (by decide))
    (outside 131 (by decide)) (reader_memset_scalar_fetch_131 base code) ?_
  simp_mmap_at
  simp only [fill_and_one_zero,nativeMask]
  by_cases even : data.regs.rdx.toNat%2=0
  · simp only [even,↓reduceIte,Effects.All]
    rw [show (176 : Int64)=(if data.regs.rdx.toNat%2=0 then 176 else 133)
      from (ite_eq_left even).symm]
    apply resume
    · rfl
    · rfl
    · simp only [even]
  · simp only [even,↓reduceIte,Effects.All,show (131+2 : Int64)=133 by rfl]
    rw [show (133 : Int64)=(if data.regs.rdx.toNat%2=0 then 176 else 133)
      from (ite_eq_right even).symm]
    apply resume
    · rfl
    · rfl
    · rfl

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_tail_extra (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (byte : UInt8) (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ index, index < readerMemsetBytes.length →
      owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → address ≠ data.regs.rdi.toBitVec+data.regs.rax.toBitVec)
    (outside : ∀ offset : Nat, offset ∈ [133,137,141,144] → base+.ofNat offset ≠ stop)
    (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (slot : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1 byte.toBitVec.toInt →
      current.zmms=data.zmms → current.regs={data.regs with rax := data.regs.rax+1} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat then 194 else 146)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+4) ⟨data,base+133⟩ := by
  have frame : ∀ address, owned address →
      (Mem.storeInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1 byte.toBitVec.toInt).get? address=
        data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index small
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using disjoint address member
  have codeAfter := bytesAt_frame frame codeOwned code
  refine runsWith_step (fill_scalar_at data base 133 code (by decide) (by decide) (by decide))
    (outside 133 (by decide)) (reader_memset_scalar_fetch_133 base code) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,low,MachineData.store,Width.bytes,slot,Effects.All]
  refine runsWith_step (fill_scalar_at _ base 137 codeAfter (by decide) (by decide) (by decide))
    (outside 137 (by decide)) (reader_memset_scalar_fetch_137 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 141 codeAfter (by decide) (by decide) (by decide))
    (outside 141 (by decide)) (reader_memset_scalar_fetch_141 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 144 codeAfter (by decide) (by decide) (by decide))
    (outside 144 (by decide)) (reader_memset_scalar_fetch_144 base codeAfter) ?_
  simp_mmap_at
  have comparison : (1+data.regs.rax.toNat)%18446744073709551616=(data.regs.rax+1).toNat := by
    simp [UInt64.toNat_add,Nat.add_comm]
  rw [comparison]
  by_cases done : data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat
  · have guard : ¬(data.regs.rax+1).toNat < data.regs.rcx.toNat := by omega
    simp only [guard,done,↓reduceIte,Effects.All]
    rw [show (194 : Int64)=(if data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat then 194 else 146)
      from (ite_eq_left done).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rax := 1+data.regs.rax}=_
      rw [UInt64.add_comm 1 data.regs.rax]
    · exact frame
  · have guard : (data.regs.rax+1).toNat < data.regs.rcx.toNat := by omega
    simp only [guard,done,↓reduceIte,Effects.All,show (144+2 : Int64)=146 by rfl]
    rw [show (146 : Int64)=(if data.regs.rcx.toNat ≤ (data.regs.rax+1).toNat then 194 else 146)
      from (ite_eq_right done).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rax := 1+data.regs.rax}=_
      rw [UInt64.add_comm 1 data.regs.rax]
    · exact frame

theorem fill_tail_nops (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [146,154,165] → base+.ofNat offset ≠ stop)
    (resume : runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨data,base+176⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+3) ⟨data,base+146⟩ := by
  refine runsWith_step (fill_scalar_at data base 146 code (by decide) (by decide) (by decide))
    (outside 146 (by decide)) (reader_memset_scalar_fetch_146 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at data base 154 code (by decide) (by decide) (by decide))
    (outside 154 (by decide)) (reader_memset_scalar_fetch_154 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at data base 165 code (by decide) (by decide) (by decide))
    (outside 165 (by decide)) (reader_memset_scalar_fetch_165 base code) ?_
  simp_mmap_at
  exact resume

end Mochi.Machine.Mread
