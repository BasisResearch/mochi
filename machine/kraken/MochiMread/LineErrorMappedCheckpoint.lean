import MochiMread.LineErrorNonzeroCheckpoint
import MochiMread.LineComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Every bounded positive mapped row reaches the native interval guard with the old cell values. -/
theorem line_error_mapped_checkpoint_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (payload : UInt64)
    (data : MachineData) (base stop : Int64) (oldStart oldEnd oldSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115584).toBitVec) payload tables.chg)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ index, index < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 index))
    (structureOwned : ∀ index, index < 16 → owned ((base+2115584).toBitVec+BitVec.ofNat 64 index))
    (payloadOwned : ∀ index, index < tables.chg.size → owned (payload.toBitVec+BitVec.ofNat 64 index))
    (startDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsi.toBitVec+BitVec.ofNat 64 index)
    (endDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (slotDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outputDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rdx.toBitVec+BitVec.ofNat 64 second)
    (startSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)
    (endSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      data.regs.rdx.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)
    (outside : ∀ pc : Nat, pc < 194 → base+.ofNat pc ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (positive : 0 < data.regs.rdi.toNat)
    (bounded : 5*data.regs.rdi.toNat ≤ (2^64-1-16)/8)
    (startWritable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some oldStart)
    (endWritable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some oldEnd)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (resume : ∀ current : MachineData,
      (∀ p, owned p → current.dmem.get? p=data.dmem.get? p) →
      current.zmms=data.zmms → current.regs.rsp=data.regs.rsp →
      current.regs.rax.toNat=Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat) →
      current.regs.r8=data.regs.rsi →
      Mem.loadInt current.dmem data.regs.rsi.toBitVec 8=
        some (Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1)) : Int) →
      Mem.loadInt current.dmem data.regs.rdx.toBitVec 8=
        some (Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat) : Int) →
      (∃ nextSlot, Mem.loadInt current.dmem (current.regs.rsp.toBitVec-8#64) 8=some nextSlot) →
      runsWith execute stop post fuel ⟨current,base+113⟩) :
    runsWith execute stop post (fuel+41) ⟨data,base⟩ := by
  let startIndex := UInt64.ofBitVec
    (data.regs.rdi.toBitVec+data.regs.rdi.toBitVec*4#64+18446744073709551611#64)
  let endIndex := UInt64.ofBitVec (data.regs.rdi.toBitVec+data.regs.rdi.toBitVec*4#64)
  let startOffset := UInt64.ofBitVec (startIndex.toBitVec*8#64+16#64)
  let endOffset := UInt64.ofBitVec (endIndex.toBitVec*8#64+16#64)
  let start := (Mochi.Disk.R2.Read.cell tables.chg startIndex.toNat).toUInt64
  let finish := (Mochi.Disk.R2.Read.cell tables.chg endIndex.toNat).toUInt64
  have startIndexExact : startIndex.toNat=5*(data.regs.rdi.toNat-1) := by
    exact reader_line_start_index_nat data.regs.rdi positive bounded
  have endIndexExact : endIndex.toNat=5*data.regs.rdi.toNat := by
    exact reader_line_end_index_nat data.regs.rdi bounded
  have startBound : startIndex.toNat ≤ (2^64-1-16)/8 := by rw [startIndexExact]; omega
  have endBound : endIndex.toNat ≤ (2^64-1-16)/8 := by simpa only [endIndexExact] using bounded
  have sizeBound : tables.chg.size < 2^64 := by have limit := mapped.lengthBound; omega
  have sizeExact : tables.chg.size.toUInt64.toNat=tables.chg.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt sizeBound]
  have startExact : start.toNat=Mochi.Disk.R2.Read.cell tables.chg startIndex.toNat := by
    change (Mochi.Disk.R2.Read.cell tables.chg startIndex.toNat).toUInt64.toNat=_
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (reader_line_cell_bound tables.chg startIndex.toNat)]
  have finishExact : finish.toNat=Mochi.Disk.R2.Read.cell tables.chg endIndex.toNat := by
    change (Mochi.Disk.R2.Read.cell tables.chg endIndex.toNat).toUInt64.toNat=_
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (reader_line_cell_bound tables.chg endIndex.toNat)]
  have sizeAddress : (base+2115592).toBitVec=(base+2115584).toBitVec+8#64 := by
    simp only [Int64.toBitVec_add,show (2115592 : Int64).toBitVec=2115592#64 by rfl,
      show (2115584 : Int64).toBitVec=2115584#64 by rfl,BitVec.add_assoc]
    rfl
  have sizeWord := mapped.sizeWord
  change Mem.loadInt data.dmem ((base+2115584).toBitVec+8#64) 8=some (tables.chg.size : Int) at sizeWord
  rw [←sizeAddress] at sizeWord
  have pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int) := mapped.pointerWord
  have startResult : start=(if startOffset.toNat+8 ≤ tables.chg.size.toUInt64.toNat then
      UInt64.ofBitVec (BitVec.ofInt 64 (Mochi.Disk.rdU64 tables.chg startOffset.toNat : Int)) else 0) := by
    simpa only [start,startOffset,sizeExact] using (reader_line_cell_read_value tables.chg startIndex startBound).symm
  have endResult : finish=(if endOffset.toNat+8 ≤ tables.chg.size.toUInt64.toNat then
      UInt64.ofBitVec (BitVec.ofInt 64 (Mochi.Disk.rdU64 tables.chg endOffset.toNat : Int)) else 0) := by
    simpa only [finish,endOffset,sizeExact] using (reader_line_cell_read_value tables.chg endIndex endBound).symm
  have windowOwned : ∀ offset : UInt64, offset.toNat+8 ≤ tables.chg.size → ∀ index, index < 8 →
      owned (payload.toBitVec+offset.toBitVec+BitVec.ofNat 64 index) := by
    intro offset fits index small
    have bits : BitVec.ofNat 64 offset.toNat=offset.toBitVec := BitVec.ofNat_toNat 64 offset.toBitVec
    have address : payload.toBitVec+offset.toBitVec+BitVec.ofNat 64 index=
        payload.toBitVec+BitVec.ofNat 64 (offset.toNat+index) := by
      simp only [BitVec.ofNat_add,bits,BitVec.add_assoc]
    rw [address]
    exact payloadOwned (offset.toNat+index) (by omega)
  have wordReadable : ∀ offset : UInt64, offset.toNat+8 ≤ tables.chg.size →
      Mem.loadInt data.dmem (payload.toBitVec+offset.toBitVec) 8=some (Mochi.Disk.rdU64 tables.chg offset.toNat : Int) := by
    intro offset fits
    have bits : BitVec.ofNat 64 offset.toNat=offset.toBitVec := BitVec.ofNat_toNat 64 offset.toBitVec
    simpa only [bits] using mapped.load_word offset.toNat fits
  have nonzero : data.regs.rdi ≠ 0 := by
    intro zero
    have number : data.regs.rdi.toNat=0 := by rw [zero]; rfl
    omega
  refine line_error_nonzero_checkpoint_exec execute executor owned data base stop tables.chg.size.toUInt64 payload
    startIndex endIndex startOffset endOffset start finish oldStart oldEnd oldSlot
    (Mochi.Disk.rdU64 tables.chg startOffset.toNat : Int) (Mochi.Disk.rdU64 tables.chg endOffset.toNat : Int)
    fuel post code helper codeOwned helperOwned (by
      intro index small
      have address : (base+2115592).toBitVec+BitVec.ofNat 64 index=
          (base+2115584).toBitVec+BitVec.ofNat 64 (8+index) := by
        rw [sizeAddress]
        simp only [BitVec.ofNat_add,show BitVec.ofNat 64 8=8#64 by rfl,BitVec.add_assoc]
      rw [address]
      exact structureOwned (8+index) (by omega))
    (by intro index small; exact structureOwned index (by omega))
    (by intro valid index small; exact windowOwned startOffset (by simpa only [sizeExact] using valid) index small)
    (by intro valid index small; exact windowOwned endOffset (by simpa only [sizeExact] using valid) index small)
    startDisjoint endDisjoint slotDisjoint outputDisjoint startSlotDisjoint endSlotDisjoint outside helperOutside
    nonzero rfl startBound rfl endBound rfl rfl (by simpa only [sizeExact] using sizeWord) pointerWord
    (by intro valid; exact wordReadable startOffset (by simpa only [sizeExact] using valid))
    (by intro valid; exact wordReadable endOffset (by simpa only [sizeExact] using valid))
    startWritable endWritable slot startResult endResult ?_
  intro current frame vectors stack value startPointer startWord endWord nextSlot
  apply resume current frame vectors stack
  · rw [value,finishExact,endIndexExact]
  · exact startPointer
  · simpa only [startExact,startIndexExact] using startWord
  · simpa only [finishExact,endIndexExact] using endWord
  · exact nextSlot

end Mochi.Machine.Mread
