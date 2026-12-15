import MochiMread.PutSliceSmallFetch
import MochiMread.MemcpyIteration

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] runsWith

/-- One fetched loop iteration copies its exact source byte and retains the caller frame. -/
theorem put_slice_small_iteration (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (byte : UInt8) (oldByte : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt d.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index < readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → address ≠ d.regs.rdi.toBitVec+d.regs.rax.toBitVec)
    (outside : ∀ offset : Nat, offset ∈ [320,325,329,333,336] → base+.ofNat offset ≠ stop)
    (readable : Mem.loadInt d.dmem (d.regs.r8.toBitVec+d.regs.rax.toBitVec) 1=some (byte.toNat : Int))
    (writable : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1=some oldByte)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1 byte.toBitVec.toInt →
      current.zmms=d.zmms →
      current.regs={d.regs with rax := d.regs.rax+1,rsi := byte.toUInt64} →
      (∀ address, owned address → current.dmem.get? address=d.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+(if d.regs.rcx.toBitVec=d.regs.rax.toBitVec+1 then 338 else 320)⟩) :
    runsWith execute stop post (fuel+5) ⟨d,base+320⟩ := by
  have frame : ∀ address, owned address →
      (Mem.storeInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1 byte.toBitVec.toInt).get? address=
        d.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index small
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using disjoint address member
  have codeAfter := bytesAt_frame frame codeOwned code
  refine runsWith_reader_scalar_step executor (outside 320 (by decide)) (put_slice_small_scalar_fetch_320 _ base code) ?_
  simp_mmap_at
  simp [readable,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 325 (by decide)) (put_slice_small_scalar_fetch_325 _ base code) ?_
  simp_mmap_at
  have low : byte.toUInt64.toBitVec.take 8=byte.toBitVec := by
    change (byte.toBitVec.setWidth 64).take 8=byte.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro index small
    simp [BitVec.take,small]
    omega
  simp only [Reg64s.get_low_W8,Reg64s.get64,low]
  simp [MachineData.store,writable,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 329 (by decide)) (put_slice_small_scalar_fetch_329 _ base codeAfter) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 333 (by decide)) (put_slice_small_scalar_fetch_333 _ base codeAfter) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 336 (by decide)) (put_slice_small_scalar_fetch_336 _ base codeAfter) ?_
  simp_mmap_at
  have equal : (1#64+d.regs.rax.toBitVec)-d.regs.rcx.toBitVec=0#64 ↔
      d.regs.rcx.toBitVec=d.regs.rax.toBitVec+1 := by
    rw [bv_sub_zero_nat]
    constructor
    · intro number
      exact (BitVec.eq_of_toNat_eq number).symm.trans (BitVec.add_comm _ _)
    · intro word
      exact congrArg BitVec.toNat (word.trans (BitVec.add_comm _ _)).symm
  simp only [equal]
  by_cases last : d.regs.rcx.toBitVec=d.regs.rax.toBitVec+1
  · simp only [last,↓reduceIte,Effects.All,show (336+2 : Int64)=338 by rfl]
    rw [show (338 : Int64)=(if d.regs.rcx.toBitVec=d.regs.rax.toBitVec+1 then 338 else 320)
      from (ite_eq_left last).symm]
    apply resume
    · rfl
    · rfl
    · change {d.regs with rax := 1+d.regs.rax,rsi := byte.toUInt64}=_
      rw [UInt64.add_comm 1 d.regs.rax]
    · exact frame
  · simp only [last,↓reduceIte,Effects.All]
    rw [show (320 : Int64)=(if d.regs.rcx.toBitVec=d.regs.rax.toBitVec+1 then 338 else 320)
      from (ite_eq_right last).symm]
    apply resume
    · rfl
    · rfl
    · change {d.regs with rax := 1+d.regs.rax,rsi := byte.toUInt64}=_
      rw [UInt64.add_comm 1 d.regs.rax]
    · exact frame

end Mochi.Machine.Mread

