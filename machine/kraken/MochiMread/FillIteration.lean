import MochiMread.FillScalar

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_scalar_at (data : MachineData) (base : Int64) (offset : Nat)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (small : offset < readerMemsetBytes.length)
    (four : readerMemsetBytes[offset]! ≠ 0xc4)
    (five : readerMemsetBytes[offset]! ≠ 0xc5) :
    stepFillUsing fetchFillScalar ⟨data,base+.ofNat offset⟩=
      stepWith fetchFillScalar ⟨data,base+.ofNat offset⟩ := by
  have byteAt : data.dmem.get? (base+.ofNat offset).toBitVec=some readerMemsetBytes[offset]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using code offset small
  apply step_fill_using_scalar
  · simpa only [byteAt,ne_eq,Option.some.injEq] using four
  · simpa only [byteAt,ne_eq,Option.some.injEq] using five

/-- One complete five-instruction tail iteration writes both bytes and uses
its actual unsigned comparison to choose the continuation. -/
theorem fill_tail_iteration (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (byte : UInt8) (oldFirst oldSecond : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ index, index < readerMemsetBytes.length →
      owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 2 →
      address ≠ data.regs.rdi.toBitVec+data.regs.rax.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [176,180,185,189,192] → base+.ofNat offset ≠ stop)
    (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (firstSlot : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec+1#64) 1=some oldSecond)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt (Mem.storeInt data.dmem
        (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1 byte.toBitVec.toInt)
        (data.regs.rdi.toBitVec+data.regs.rax.toBitVec+1#64) 1 byte.toBitVec.toInt →
      current.zmms=data.zmms → current.regs={data.regs with rax := data.regs.rax+2} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if (data.regs.rax.toBitVec+2#64).toNat < data.regs.rcx.toNat then 176 else 194)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5) ⟨data,base+176⟩ := by
  let first := Mem.storeInt data.dmem (data.regs.rdi.toBitVec+data.regs.rax.toBitVec) 1
    byte.toBitVec.toInt
  let second := Mem.storeInt first (data.regs.rdi.toBitVec+data.regs.rax.toBitVec+1#64) 1
    byte.toBitVec.toInt
  have frameFirst : ∀ address, owned address → first.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index small
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using disjoint address member 0 (by decide)
  have frameSecond : ∀ address, owned address → second.get? address=first.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index small
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using disjoint address member 1 (by decide)
  have codeFirst := bytesAt_frame frameFirst codeOwned code
  have codeSecond := bytesAt_frame frameSecond codeOwned codeFirst
  obtain ⟨newSecond,secondWritable⟩ := store_int_readable_word data.dmem
    (data.regs.rdi.toBitVec+data.regs.rax.toBitVec)
    (data.regs.rdi.toBitVec+data.regs.rax.toBitVec+1#64) 1 1
    byte.toBitVec.toInt oldSecond secondSlot
  refine runsWith_step (fill_scalar_at data base 176 code (by decide) (by decide) (by decide))
    (outside 176 (by decide)) (reader_memset_scalar_fetch_176 base code) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,low]
  simp only [MachineData.store,Width.bytes,firstSlot,Effects.All]
  refine runsWith_step (fill_scalar_at _ base 180 codeFirst (by decide) (by decide) (by decide))
    (outside 180 (by decide)) (reader_memset_scalar_fetch_180 base codeFirst) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,low]
  simp only [MachineData.store,Width.bytes,secondWritable,Effects.All]
  refine runsWith_step (fill_scalar_at _ base 185 codeSecond (by decide) (by decide) (by decide))
    (outside 185 (by decide)) (reader_memset_scalar_fetch_185 base codeSecond) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 189 codeSecond (by decide) (by decide) (by decide))
    (outside 189 (by decide)) (reader_memset_scalar_fetch_189 base codeSecond) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 192 codeSecond (by decide) (by decide) (by decide))
    (outside 192 (by decide)) (reader_memset_scalar_fetch_192 base codeSecond) ?_
  simp_mmap_at
  have comparison : (2+data.regs.rax.toNat)%18446744073709551616=
      (data.regs.rax.toBitVec+2#64).toNat := by
    simp [BitVec.toNat_add,Nat.add_comm]
  rw [comparison]
  by_cases again : (data.regs.rax.toBitVec+2#64).toNat < data.regs.rcx.toNat
  · simp only [again,decide_true,↓reduceIte,Effects.All,show (192+2 : Int64)=194 by rfl]
    rw [show (176 : Int64)=(if (data.regs.rax.toBitVec+2#64).toNat < data.regs.rcx.toNat then 176 else 194)
      from (ite_eq_left again).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rax := 2+data.regs.rax}=_
      rw [UInt64.add_comm 2 data.regs.rax]
    · intro address member
      exact (frameSecond address member).trans (frameFirst address member)
  · simp only [again,decide_false,↓reduceIte,Effects.All,show (192+2 : Int64)=194 by rfl]
    rw [show (194 : Int64)=(if (data.regs.rax.toBitVec+2#64).toNat < data.regs.rcx.toNat then 176 else 194)
      from (ite_eq_right again).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rax := 2+data.regs.rax}=_
      rw [UInt64.add_comm 2 data.regs.rax]
    · intro address member
      exact (frameSecond address member).trans (frameFirst address member)

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap

/-- Two consecutive byte stores retain every other in-range byte. -/
theorem fill_pair_load (mem : DataMem) (destination : BitVec 64) (byte : UInt8)
    (count index offset : Nat) (fits : count < 2^64) (pair : index+1 < count) (small : offset < count) :
    Mem.loadInt
      (Mem.storeInt (Mem.storeInt mem (destination+BitVec.ofNat 64 index) 1 byte.toBitVec.toInt)
        (destination+BitVec.ofNat 64 (index+1)) 1 byte.toBitVec.toInt)
      (destination+BitVec.ofNat 64 offset) 1=
        if offset=index ∨ offset=index+1 then some (byte.toNat : Int)
        else Mem.loadInt mem (destination+BitVec.ofNat 64 offset) 1 := by
  by_cases second : offset=index+1
  · subst offset
    simp only [or_true,↓reduceIte]
    exact load_stored_byte _ _ byte
  · by_cases first : offset=index
    · subst offset
      rw [load_store_byte_other]
      · simpa using load_stored_byte mem (destination+BitVec.ofNat 64 index) byte
      · exact offset_address_ne destination index (index+1) (by omega) (by omega) (by omega)
    · simp only [first,second,or_self,↓reduceIte]
      rw [load_store_byte_other,load_store_byte_other]
      · exact offset_address_ne destination offset index (by omega) (by omega) first
      · exact offset_address_ne destination offset (index+1) (by omega) (by omega) second

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_vector_at (data : MachineData) (base : Int64) (offset : Nat)
    (decoded : FillVectorDecoded) (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (small : offset < readerMemsetBytes.length)
    (encoded : readerMemsetBytes[offset]! =0xc4 ∨ readerMemsetBytes[offset]! =0xc5)
    (fetched : fillVectorFetch data.dmem (base+.ofNat offset)=some decoded) :
    stepFillUsing fetchFillScalar ⟨data,base+.ofNat offset⟩=
      fillVectorInstruction decoded ⟨data,base+.ofNat offset⟩ := by
  have byteAt : data.dmem.get? (base+.ofNat offset).toBitVec=some readerMemsetBytes[offset]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using code offset small
  have hasVex : data.dmem.get? (base+.ofNat offset).toBitVec=some 0xc4 ∨
      data.dmem.get? (base+.ofNat offset).toBitVec=some 0xc5 := by
    rcases encoded with four | five
    · exact Or.inl (byteAt.trans (congrArg some four))
    · exact Or.inr (byteAt.trans (congrArg some five))
  simp only [stepFillUsing,hasVex,↓reduceIte]
  exact step_fill_vector _ decoded hasVex fetched

/-- The real unrolled vector loop stores both 32-byte words, advances its
pointer by 64 and compares that pointer with the actual loop endpoint. -/
theorem fill_vector_iteration (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (word : BitVec 256) (oldFirst oldSecond : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ index, index < readerMemsetBytes.length →
      owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 64 →
      address ≠ data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [80,84,88,93,96] → base+.ofNat offset ≠ stop)
    (lanes : data.zmms.get (.ymm .mm0)=word)
    (firstSlot : Mem.loadInt data.dmem data.regs.rdx.toBitVec 32=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem (data.regs.rdx.toBitVec+32#64) 32=some oldSecond)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt (Mem.storeInt data.dmem data.regs.rdx.toBitVec 32 word.toInt)
        (data.regs.rdx.toBitVec+32#64) 32 word.toInt →
      current.zmms=data.zmms → current.regs={data.regs with rdx := data.regs.rdx+64} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if data.regs.r8.toBitVec=data.regs.rdx.toBitVec+64#64 then 98 else 80)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5) ⟨data,base+80⟩ := by
  let first := Mem.storeInt data.dmem data.regs.rdx.toBitVec 32 word.toInt
  let second := Mem.storeInt first (data.regs.rdx.toBitVec+32#64) 32 word.toInt
  have frameFirst : ∀ address, owned address → first.get? address=data.dmem.get? address := by
    intro address member
    exact Mem.get?_storeInt_of_ne data.dmem _ address 32 word.toInt
      (fun index small => disjoint address member index (by omega))
  have frameSecond : ∀ address, owned address → second.get? address=first.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index small
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using disjoint address member (32+index) (by omega)
  have codeFirst := bytesAt_frame frameFirst codeOwned code
  have codeSecond := bytesAt_frame frameSecond codeOwned codeFirst
  obtain ⟨newSecond,secondWritable⟩ := store_int_readable_word data.dmem data.regs.rdx.toBitVec
    (data.regs.rdx.toBitVec+32#64) 32 32 word.toInt oldSecond secondSlot
  refine runsWith_summary (outside 80 (by decide)) ?_
  rw [show (80 : Int64)=Int64.ofNat 80 by rfl]
  rw [fill_vector_at data base 80 _ code (by decide) (by decide)
    (reader_memset_vector_fetch_80 base code)]
  simp [fillVectorInstruction,MachineData.setAvx,MachineData.storeAvx,base_address,
    Reg64s.get64,Effects.All,AvxWidth.bytes,firstSlot,lanes]
  simp only [Int64.add_assoc,show (80+4 : Int64)=84 by rfl]
  refine runsWith_step (fill_scalar_at _ base 84 codeFirst (by decide) (by decide) (by decide))
    (outside 84 (by decide)) (reader_memset_scalar_fetch_84 base codeFirst) ?_
  simp_mmap_at
  refine runsWith_summary (outside 88 (by decide)) ?_
  simp only [show (84+4 : Int64)=88 by rfl]
  rw [show (88 : Int64)=Int64.ofNat 88 by rfl]
  rw [fill_vector_at _ base 88 _ codeFirst (by decide) (by decide)
    (reader_memset_vector_fetch_88 base codeFirst)]
  have secondAddress : (64#64+data.regs.rdx.toBitVec)+18446744073709551584#64=data.regs.rdx.toBitVec+32#64 := by
    rw [BitVec.add_comm 64#64 data.regs.rdx.toBitVec,BitVec.add_assoc]
    rfl
  simp [fillVectorInstruction,MachineData.setAvx,MachineData.storeAvx,base_address,
    Reg64s.get64,Effects.All,AvxWidth.bytes,secondAddress,secondWritable,lanes]
  simp only [Int64.add_assoc,show (88+5 : Int64)=93 by rfl]
  refine runsWith_step (fill_scalar_at _ base 93 codeSecond (by decide) (by decide) (by decide))
    (outside 93 (by decide)) (reader_memset_scalar_fetch_93 base codeSecond) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 96 codeSecond (by decide) (by decide) (by decide))
    (outside 96 (by decide)) (reader_memset_scalar_fetch_96 base codeSecond) ?_
  simp_mmap_at
  have equal : (64#64+data.regs.rdx.toBitVec)-data.regs.r8.toBitVec=0#64 ↔
      data.regs.r8.toBitVec=data.regs.rdx.toBitVec+64#64 := by
    rw [bv_sub_zero_nat]
    constructor
    · intro number
      exact (BitVec.eq_of_toNat_eq number).symm.trans (BitVec.add_comm _ _)
    · intro bits
      exact congrArg BitVec.toNat ((BitVec.add_comm _ _).trans bits.symm)
  simp only [equal]
  by_cases last : data.regs.r8.toBitVec=data.regs.rdx.toBitVec+64#64
  · simp only [last,↓reduceIte,Effects.All,show (96+2 : Int64)=98 by rfl]
    rw [show (98 : Int64)=(if data.regs.r8.toBitVec=data.regs.rdx.toBitVec+64#64 then 98 else 80)
      from (ite_eq_left last).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rdx := 64+data.regs.rdx}=_
      rw [UInt64.add_comm 64 data.regs.rdx]
    · intro address member
      exact (frameSecond address member).trans (frameFirst address member)
  · simp only [last,↓reduceIte,Effects.All]
    rw [show (80 : Int64)=(if data.regs.r8.toBitVec=data.regs.rdx.toBitVec+64#64 then 98 else 80)
      from (ite_eq_right last).symm]
    apply resume
    · rfl
    · rfl
    · change {data.regs with rdx := 64+data.regs.rdx}=_
      rw [UInt64.add_comm 64 data.regs.rdx]
    · intro address member
      exact (frameSecond address member).trans (frameFirst address member)

end Mochi.Machine.Mread
