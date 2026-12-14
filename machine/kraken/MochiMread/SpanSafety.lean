import MochiMread.SpanProjection

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem span_refines_safe (owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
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
    ∀ count, safeForWith (optionalCpuEngine spanCpu) stop count ⟨data,base⟩ := by
  exact runsWith_safeFor _ _ _ 47 _ (span_refines_exec owned tables output payload data base stop oldSlot oldOffset oldLength mapped code helper codeOwned helperOwned stackOwned structureOwned payloadOwned slotDisjoint offsetDisjoint lengthDisjoint outputDisjoint offsetSlotDisjoint lengthSlotDisjoint outside helperOutside offsetWritable lengthWritable slot returnWord escaped countValid rowValid)

theorem span_refines_witness (owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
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
    ∃ final, final.pc=stop ∧ (fun final => ∃ offset length flag,
      (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=(Except.ok (offset,length,flag),output) ∧
      SpanReturn owned data offset length flag.toNat.toUInt64 final) final := by
  exact runsWith_witness _ _ _ 47 _ (span_refines_exec owned tables output payload data base stop oldSlot oldOffset oldLength mapped code helper codeOwned helperOwned stackOwned structureOwned payloadOwned slotDisjoint offsetDisjoint lengthDisjoint outputDisjoint offsetSlotDisjoint lengthSlotDisjoint outside helperOutside offsetWritable lengthWritable slot returnWord escaped countValid rowValid)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_refines_safe
#print axioms Mochi.Machine.Mread.span_refines_witness
