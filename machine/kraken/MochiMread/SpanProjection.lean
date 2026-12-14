import MochiMread.SpanComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

theorem span_high_native_bool (value : UInt64) :
    UInt64.ofBitVec (value.toBitVec >>> 63)=((value.toNat/2^63%2==1).toNat).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec,span_high_word_value]
  have bound := span_high_quotient_bound value
  have cases : value.toNat/2^63=0 ∨ value.toNat/2^63=1 := by omega
  rcases cases with zero | one
  · simp [zero]
  · simp [one]

/-- Every admitted mapped escape span returns the unchanged spanAt result through all native instructions. -/
theorem span_refines_exec (owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (output : ByteArray) (payload : UInt64) (data : MachineData) (base stop : Int64)
    (oldSlot oldOffset oldLength : Int)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115808).toBitVec) payload tables.big)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (codeOwned : ∀ index, index<readerSpanBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index<8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (structureOwned : ∀ index, index<16 → owned ((base+2115808).toBitVec+BitVec.ofNat 64 index))
    (payloadOwned : ∀ index, index<tables.big.size → owned (payload.toBitVec+BitVec.ofNat 64 index))
    (slotDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (offsetDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsi.toBitVec+BitVec.ofNat 64 index)
    (lengthDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (outputDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first≠data.regs.rdx.toBitVec+BitVec.ofNat 64 last)
    (offsetSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)
    (lengthSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.rdx.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)
    (outside : ∀ pc : Nat, pc<189 → base+Int64.ofNat pc≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (offsetWritable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some oldLength)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)
    (escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2) :
    runsWith (optionalCpuEngine spanCpu) stop (fun final => ∃ offset length flag,
      (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=(Except.ok (offset,length,flag),output) ∧
      SpanReturn owned data offset length flag.toNat.toUInt64 final) 47 ⟨data,base⟩ := by
  let row := UInt64.ofBitVec (0x3fffffffffffffff#64 &&& data.regs.rdi.toBitVec)
  let count := (Mochi.Disk.rdU64 tables.big 8).toUInt64
  let half := UInt64.ofBitVec (count.toBitVec >>> 1)
  let firstOffset := UInt64.ofBitVec ((row.toBitVec+row.toBitVec)*8#64+16#64)
  let lastOffset := UInt64.ofBitVec ((row.toBitVec+row.toBitVec)*8#64+24#64)
  let firstValue := (Mochi.Disk.R2.Read.cell tables.big (2*row.toNat)).toUInt64
  let lastValue := (Mochi.Disk.R2.Read.cell tables.big (2*row.toNat+1)).toUInt64
  have rowExact : row.toNat=data.regs.rdi.toNat%2^62 := by
    change (0x3fffffffffffffff#64 &&& data.regs.rdi.toBitVec).toNat=_
    rw [BitVec.and_comm]
    exact span_row_word_value _
  have long : 16≤tables.big.size := by
    by_cases shorter : tables.big.size<16
    · simp only [shorter,↓reduceIte] at countValid
      omega
    · omega
  have admitted : Mochi.Disk.rdU64 tables.big 8≤(tables.big.size-16)/8 := by
    simpa only [show ¬tables.big.size<16 by omega,↓reduceIte] using countValid
  have rowInside : row.toNat<Mochi.Disk.rdU64 tables.big 8/2 := by
    simpa only [rowExact,Mochi.Disk.R2.Read.esc] using rowValid
  have windows := span_cell_windows tables.big.size (Mochi.Disk.rdU64 tables.big 8) row.toNat
    mapped.lengthBound admitted rowInside
  have offsets := span_cell_addresses row windows.2.2.2
  have firstExact : firstOffset.toNat=16+8*(2*row.toNat) := offsets.2.1
  have lastExact : lastOffset.toNat=16+8*(2*row.toNat+1) := offsets.2.2
  have firstBound : 2*row.toNat≤(2^64-1-16)/8 := by omega
  have lastBound : 2*row.toNat+1≤(2^64-1-16)/8 := windows.2.2.1
  have firstValueExact : firstValue.toNat=Mochi.Disk.R2.Read.cell tables.big (2*row.toNat) := by
    change (Mochi.Disk.R2.Read.cell tables.big (2*row.toNat)).toUInt64.toNat=_
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (reader_line_cell_bound tables.big (2*row.toNat))]
  have lastValueExact : lastValue.toNat=Mochi.Disk.R2.Read.cell tables.big (2*row.toNat+1) := by
    change (Mochi.Disk.R2.Read.cell tables.big (2*row.toNat+1)).toUInt64.toNat=_
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (reader_line_cell_bound tables.big (2*row.toNat+1))]
  have countExact : count.toNat=Mochi.Disk.rdU64 tables.big 8 := by
    change (Mochi.Disk.rdU64 tables.big 8).toUInt64.toNat=_
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (rdU64_bound tables.big 8)]
  have sizeExact : tables.big.size.toUInt64.toNat=tables.big.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by have bound := mapped.lengthBound; omega)]
  have sizeAddress : (base+2115816).toBitVec=(base+2115808).toBitVec+8#64 := by
    simp only [Int64.toBitVec_add,show (2115816 : Int64).toBitVec=2115816#64 by rfl,
      show (2115808 : Int64).toBitVec=2115808#64 by rfl,BitVec.add_assoc]
    rfl
  have sizeWord := mapped.sizeWord
  change Mem.loadInt data.dmem ((base+2115808).toBitVec+8#64) 8=some (tables.big.size : Int) at sizeWord
  rw [←sizeAddress] at sizeWord
  have windowOwned (offset : UInt64) (fits : offset.toNat+8≤tables.big.size) :
      ∀ index, index<8 → owned (payload.toBitVec+offset.toBitVec+BitVec.ofNat 64 index) := by
    intro index bounded
    have bits : BitVec.ofNat 64 offset.toNat=offset.toBitVec := BitVec.ofNat_toNat 64 offset.toBitVec
    have address : payload.toBitVec+offset.toBitVec+BitVec.ofNat 64 index=
        payload.toBitVec+BitVec.ofNat 64 (offset.toNat+index) := by
      simp only [BitVec.ofNat_add,bits,BitVec.add_assoc]
    rw [address]
    exact payloadOwned (offset.toNat+index) (by omega)
  have firstFits : firstOffset.toNat+8≤tables.big.size := by rw [firstExact]; exact windows.1
  have lastFits : lastOffset.toNat+8≤tables.big.size := by rw [lastExact]; exact windows.2.1
  have wordReadable (offset : UInt64) (fits : offset.toNat+8≤tables.big.size) :
      Mem.loadInt data.dmem (payload.toBitVec+offset.toBitVec) 8=some (Mochi.Disk.rdU64 tables.big offset.toNat : Int) := by
    have bits : BitVec.ofNat 64 offset.toNat=offset.toBitVec := BitVec.ofNat_toNat 64 offset.toBitVec
    simpa only [bits] using mapped.load_word offset.toNat fits
  have firstReadable : Mem.loadInt data.dmem (payload.toBitVec+firstOffset.toBitVec) 8=some (firstValue.toNat : Int) := by
    rw [firstValueExact]
    simpa only [firstExact,Mochi.Disk.R2.Read.cell,show ¬(2^64-1-16)/8<2*row.toNat by omega,↓reduceIte]
      using wordReadable firstOffset firstFits
  have lastReadable : Mem.loadInt data.dmem (payload.toBitVec+lastOffset.toBitVec) 8=some (lastValue.toNat : Int) := by
    rw [lastValueExact]
    simpa only [lastExact,Mochi.Disk.R2.Read.cell,show ¬(2^64-1-16)/8<2*row.toNat+1 by omega,↓reduceIte]
      using wordReadable lastOffset lastFits
  have native := span_valid_exec owned data base stop tables.big.size.toUInt64 payload count row half
    firstOffset lastOffset firstValue lastValue oldSlot oldOffset oldLength code helper codeOwned helperOwned stackOwned
    (by
      intro index bounded
      rw [sizeAddress]
      have address : (base+2115808).toBitVec+8#64+BitVec.ofNat 64 index=
          (base+2115808).toBitVec+BitVec.ofNat 64 (8+index) := by
        simp only [BitVec.ofNat_add,show BitVec.ofNat 64 8=8#64 by rfl,BitVec.add_assoc]
      rw [address]
      exact structureOwned (8+index) (by omega))
    (by simpa only [show (8 : UInt64).toBitVec=8#64 by rfl] using windowOwned 8 (by change 8+8≤tables.big.size; omega))
    (windowOwned firstOffset firstFits) (windowOwned lastOffset lastFits)
    slotDisjoint offsetDisjoint lengthDisjoint outputDisjoint offsetSlotDisjoint lengthSlotDisjoint outside helperOutside
    (by simpa only [sizeExact] using sizeWord) mapped.pointerWord
    (by simpa only [countExact,show BitVec.ofNat 64 8=8#64 by rfl] using mapped.load_word 8 (by omega))
    firstReadable lastReadable offsetWritable lengthWritable slot returnWord
    (by simpa only [sizeExact] using long) (by simpa only [countExact,sizeExact] using admitted)
    (by simpa only [countExact,Mochi.Disk.R2.Read.esc] using rowValid) rfl rfl rfl rfl
    (by simpa only [sizeExact] using firstFits) (by simpa only [sizeExact] using lastFits)
  apply runsWith_post_mono (h := native)
  intro final returned
  let logicalLength := Mochi.Disk.R2.Read.cell tables.big (2*row.toNat+1)
  refine ⟨Mochi.Disk.R2.Read.cell tables.big (2*row.toNat),logicalLength%2^63,
    logicalLength/2^63%2==1,?_,?_⟩
  · simpa only [rowExact,Mochi.Disk.R2.Read.esc,Mochi.Disk.R2.Read.flagB,logicalLength] using
      span_escape_valid_spec tables data.regs.rdi.toNat output escaped countValid rowValid
  · simpa only [firstValueExact,lastValueExact,span_high_native_bool,logicalLength] using returned

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_high_native_bool
#print axioms Mochi.Machine.Mread.span_refines_exec
