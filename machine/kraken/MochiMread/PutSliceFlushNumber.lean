import MochiMread.PutSliceFlushPrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The inline retry restores write's syscall number from the stdout descriptor. -/
theorem put_slice_flush_number_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+416 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+419⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+416⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_flush_scalar_fetch_416 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- Every positive bounded write reduces the remaining count without word wrap. -/
theorem flush_remaining_progress (remaining written : UInt64)
    (positive : 0 < written.toNat) (bounded : written.toNat ≤ remaining.toNat) :
    (remaining-written).toNat=remaining.toNat-written.toNat ∧
      (remaining-written).toNat < remaining.toNat := by
  have order : written ≤ remaining := by simpa only [UInt64.le_iff_toNat_le] using bounded
  have exactCount := UInt64.toNat_sub_of_le remaining written order
  exact ⟨exactCount,by rw [exactCount]; omega⟩

/-- Pointer addition preserves the exact logical prefix offset at machine-word width. -/
theorem flush_pointer_advance (start written : UInt64) (done : Nat) :
    UInt64.ofBitVec (start.toBitVec+BitVec.ofNat 64 done)+written=
      UInt64.ofBitVec (start.toBitVec+BitVec.ofNat 64 (done+written.toNat)) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add]
  change (start.toBitVec+BitVec.ofNat 64 done)+written.toBitVec=
    start.toBitVec+BitVec.ofNat 64 (done+written.toNat)
  have bits : BitVec.ofNat 64 written.toNat=written.toBitVec := BitVec.ofNat_toNat 64 written.toBitVec
  simp only [BitVec.ofNat_add,bits,BitVec.add_assoc]

/-- Two equally sized byte sequences read at the same address are equal. -/
theorem bytesAt_unique (mem : DataMem) (address : BitVec 64) (first second : List UInt8)
    (firstRead : BytesAt mem address first) (secondRead : BytesAt mem address second)
    (length : first.length=second.length) : first=second := by
  apply List.ext_getElem?
  intro index
  by_cases small : index < first.length
  · have other : index < second.length := by omega
    have same := (firstRead index small).symm.trans (secondRead index other)
    simpa only [getElem!_pos first index small,getElem!_pos second index other,
      List.getElem?_eq_getElem small,List.getElem?_eq_getElem other] using same
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Mochi.Machine.Mread
