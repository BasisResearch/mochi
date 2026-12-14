import MochiMread.FillTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing BitVec.replicate

theorem runsWith_fill_vector_step {data : MachineData} {base stop : Int64} {offset : Nat}
    {decoded : FillVectorDecoded} {fuel : Nat} {post : MachineState → Prop}
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (small : offset < readerMemsetBytes.length)
    (encoded : readerMemsetBytes[offset]! =0xc4 ∨ readerMemsetBytes[offset]! =0xc5)
    (outside : base+.ofNat offset ≠ stop)
    (fetched : fillVectorFetch data.dmem (base+.ofNat offset)=some decoded)
    (next : (fillVectorInstruction decoded ⟨data,base+.ofNat offset⟩).All
      (runsWith (stepFillUsing fetchFillScalar) stop post fuel)) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+1) ⟨data,base+.ofNat offset⟩ := by
  refine runsWith_summary outside ?_
  rw [fill_vector_at data base offset decoded code small encoded fetched]
  exact next

theorem fill_vector_prefix (data : MachineData) (base stop : Int64) (byte : UInt8)
    (aligned : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [30,33,37,40,44,49,53,55] → base+.ofNat offset ≠ stop)
    (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (computed : (18446744073709551584 : UInt64) &&& data.regs.rcx=aligned)
    (resume : ∀ current : MachineData, current.dmem=data.dmem →
      current.zmms=(data.setAvxReg (.ymm .mm0) (byte.toBitVec.replicate 32)).zmms →
      current.regs={data.regs with rax := aligned,rdx := data.regs.rdi,r8 := data.regs.rdi+aligned} →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if aligned.toNat/32%2=0 then 80 else 57)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+8) ⟨data,base+30⟩ := by
  have lowByte : ((data.zmms.set (.xmm .mm0)
      ((data.regs.rsi.toBitVec.take 32).setWidth 128)).get (.xmm .mm0)).take 8=byte.toBitVec := by
    change ((data.setAvxReg (.xmm .mm0) ((data.regs.rsi.toBitVec.take 32).setWidth 128)).zmms.get
      (.xmm .mm0)).take 8=byte.toBitVec
    rw [fill_move_low_byte,low]
  refine runsWith_step (fill_scalar_at data base 30 code (by decide) (by decide) (by decide))
    (outside 30 (by decide)) (reader_memset_scalar_fetch_30 base code) ?_
  simp_mmap_at
  simp only [show (30+3 : Int64)=Int64.ofNat 33 by rfl]
  refine runsWith_fill_vector_step code (by decide) (by decide) (outside 33 (by decide))
    (reader_memset_vector_fetch_33 base code) ?_
  simp only [fillVectorInstruction,Reg64s.get64,Effects.All,MachineData.setAvxReg]
  simp only [Int64.add_assoc,show (Int64.ofNat 33+Int64.ofNat 4 : Int64)=37 by rfl]
  refine runsWith_step (fill_scalar_at _ base 37 code (by decide) (by decide) (by decide))
    (outside 37 (by decide)) (reader_memset_scalar_fetch_37 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 40 code (by decide) (by decide) (by decide))
    (outside 40 (by decide)) (reader_memset_scalar_fetch_40 base code) ?_
  simp_mmap_at
  intro andFlag
  rw [UInt64.and_comm data.regs.rcx 18446744073709551584,computed]
  simp only [show (40+4 : Int64)=Int64.ofNat 44 by rfl]
  refine runsWith_fill_vector_step code (by decide) (by decide) (outside 44 (by decide))
    (reader_memset_vector_fetch_44 base code) ?_
  simp only [fillVectorInstruction,Effects.All,MachineData.setAvxReg]
  rw [lowByte]
  simp only [Int64.add_assoc,show (Int64.ofNat 44+Int64.ofNat 5 : Int64)=49 by rfl]
  refine runsWith_step (fill_scalar_at _ base 49 code (by decide) (by decide) (by decide))
    (outside 49 (by decide)) (reader_memset_scalar_fetch_49 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 53 code (by decide) (by decide) (by decide))
    (outside 53 (by decide)) (reader_memset_scalar_fetch_53 base code) ?_
  simp_mmap_at
  intro testFlag
  refine runsWith_step (fill_scalar_at _ base 55 code (by decide) (by decide) (by decide))
    (outside 55 (by decide)) (reader_memset_scalar_fetch_55 base code) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,fill_block_parity,UInt64.toNat_toBitVec]
  by_cases even : aligned.toNat/32%2=0
  · simp only [even,↓reduceIte,Effects.All]
    rw [show (80 : Int64)=(if aligned.toNat/32%2=0 then 80 else 57)
      from (ite_eq_left even).symm]
    apply resume
    · rfl
    · simp [MachineData.setAvxReg,RegZmms.set,RegZmms.set512,AvxReg.base,BitVec.replicate]
    · rfl
  · simp only [even,↓reduceIte,Effects.All,show (55+2 : Int64)=57 by rfl]
    rw [show (57 : Int64)=(if aligned.toNat/32%2=0 then 80 else 57)
      from (ite_eq_right even).symm]
    apply resume
    · rfl
    · simp [MachineData.setAvxReg,RegZmms.set,RegZmms.set512,AvxReg.base,BitVec.replicate]
    · rfl

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_leading_block (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (word : BitVec 256) (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ index, index < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 32 →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [57,61,65,68,70] → base+.ofNat offset ≠ stop)
    (lanes : data.zmms.get (.ymm .mm0)=word)
    (slot : Mem.loadInt data.dmem data.regs.rdi.toBitVec 32=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.rdi.toBitVec 32 word.toInt →
      current.zmms=data.zmms → current.regs={data.regs with rdx := data.regs.rdi+32} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if data.regs.r8.toBitVec=data.regs.rdi.toBitVec+32#64 then 98 else 80)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5) ⟨data,base+57⟩ := by
  have frame : ∀ address, owned address →
      (Mem.storeInt data.dmem data.regs.rdi.toBitVec 32 word.toInt).get? address=data.dmem.get? address := by
    intro address member
    exact Mem.get?_storeInt_of_ne data.dmem _ address 32 word.toInt (disjoint address member)
  have codeAfter := bytesAt_frame frame codeOwned code
  refine runsWith_step (fill_scalar_at data base 57 code (by decide) (by decide) (by decide))
    (outside 57 (by decide)) (reader_memset_scalar_fetch_57 base code) ?_
  simp_mmap_at
  simp only [show (57+4 : Int64)=Int64.ofNat 61 by rfl]
  refine runsWith_fill_vector_step code (by decide) (by decide) (outside 61 (by decide))
    (reader_memset_vector_fetch_61 base code) ?_
  simp [fillVectorInstruction,MachineData.setAvx,MachineData.storeAvx,base_address,
    Reg64s.get64,Effects.All,AvxWidth.bytes,slot,lanes]
  simp only [Int64.add_assoc,show (Int64.ofNat 61+Int64.ofNat 4 : Int64)=65 by rfl]
  refine runsWith_step (fill_scalar_at _ base 65 codeAfter (by decide) (by decide) (by decide))
    (outside 65 (by decide)) (reader_memset_scalar_fetch_65 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 68 codeAfter (by decide) (by decide) (by decide))
    (outside 68 (by decide)) (reader_memset_scalar_fetch_68 base codeAfter) ?_
  simp_mmap_at
  have equal : data.regs.rdi.toBitVec+32#64-data.regs.r8.toBitVec=0#64 ↔
      data.regs.r8.toBitVec=data.regs.rdi.toBitVec+32#64 := by
    rw [bv_sub_zero_nat]
    constructor
    · intro value
      exact (BitVec.eq_of_toNat_eq value).symm
    · intro value
      exact congrArg BitVec.toNat value.symm
  simp only [equal]
  by_cases last : data.regs.r8.toBitVec=data.regs.rdi.toBitVec+32#64
  · simp only [last,↓reduceIte,Effects.All]
    apply runsWith_fuel_mono (n := fuel) (by omega)
    rw [show (98 : Int64)=(if data.regs.r8.toBitVec=data.regs.rdi.toBitVec+32#64 then 98 else 80)
      from (ite_eq_left last).symm]
    apply resume
    · rfl
    · rfl
    · rfl
    · exact frame
  · simp only [last,↓reduceIte,Effects.All,show (68+2 : Int64)=70 by rfl]
    refine runsWith_step (fill_scalar_at _ base 70 codeAfter (by decide) (by decide) (by decide))
      (outside 70 (by decide)) (reader_memset_scalar_fetch_70 base codeAfter) ?_
    simp_mmap_at
    simp only [show (70+10 : Int64)=80 by rfl]
    rw [show (80 : Int64)=(if data.regs.r8.toBitVec=data.regs.rdi.toBitVec+32#64 then 98 else 80)
      from (ite_eq_right last).symm]
    apply resume
    · rfl
    · rfl
    · rfl
    · exact frame

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_vector_finish (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [98,101,103,202,205] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem →
      current.zmms=clearUpperVectors data.zmms → current.regs=data.regs →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel
        ⟨current,base+(if data.regs.rcx=data.regs.rax then 194 else 106)⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+4) ⟨data,base+98⟩ := by
  refine runsWith_step (fill_scalar_at data base 98 code (by decide) (by decide) (by decide))
    (outside 98 (by decide)) (reader_memset_scalar_fetch_98 base code) ?_
  simp_mmap_at
  refine runsWith_step (fill_scalar_at _ base 101 code (by decide) (by decide) (by decide))
    (outside 101 (by decide)) (reader_memset_scalar_fetch_101 base code) ?_
  simp_mmap_at
  have equal : data.regs.rcx.toBitVec-data.regs.rax.toBitVec=0#64 ↔ data.regs.rcx=data.regs.rax := by
    rw [bv_sub_zero_nat]
    exact UInt64.toNat_inj
  simp only [equal]
  by_cases done : data.regs.rcx=data.regs.rax
  · simp only [done,↓reduceIte,Effects.All]
    simp only [show (202 : Int64)=Int64.ofNat 202 by rfl]
    refine runsWith_fill_vector_step code (by decide) (by decide) (outside 202 (by decide))
      (reader_memset_vector_fetch_202 base code) ?_
    simp only [fillVectorInstruction,Effects.All]
    simp only [Int64.add_assoc,show (Int64.ofNat 202+Int64.ofNat 3 : Int64)=205 by rfl]
    refine runsWith_step (fill_scalar_at _ base 205 code (by decide) (by decide) (by decide))
      (outside 205 (by decide)) (reader_memset_scalar_fetch_205 base code) ?_
    simp_mmap_at
    rw [show (194 : Int64)=(if data.regs.rcx=data.regs.rax then 194 else 106)
      from (ite_eq_left done).symm]
    apply resume
    · rfl
    · rfl
    · rfl
  · simp only [done,↓reduceIte,Effects.All,show (101+2 : Int64)=Int64.ofNat 103 by rfl]
    refine runsWith_fill_vector_step code (by decide) (by decide) (outside 103 (by decide))
      (reader_memset_vector_fetch_103 base code) ?_
    simp only [fillVectorInstruction,Effects.All]
    simp only [Int64.add_assoc,show (Int64.ofNat 103+Int64.ofNat 3 : Int64)=106 by rfl]
    apply runsWith_fuel_mono (n := fuel) (by omega)
    rw [show (106 : Int64)=(if data.regs.rcx=data.regs.rax then 194 else 106)
      from (ite_eq_right done).symm]
    apply resume
    · rfl
    · rfl
    · rfl

end Mochi.Machine.Mread
