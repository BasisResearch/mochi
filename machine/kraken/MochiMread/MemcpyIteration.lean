import MochiMread.MemcpyEmpty
import MochiMmap.EqHeader
import MochiMmap.Stack

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith

/-- One fetched loop iteration copies its exact source byte and retains the caller frame. -/
theorem reader_memcpy_iteration (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (byte : UInt8) (oldByte : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (codeOwned : ∀ index, index < readerMemcpyBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → address ≠ d.regs.rdi.toBitVec+d.regs.rax.toBitVec)
    (outside : ∀ offset : Nat, offset ∈ [16,20,23,27,30] → base+.ofNat offset ≠ stop)
    (readable : Mem.loadInt d.dmem (d.regs.rsi.toBitVec+d.regs.rax.toBitVec) 1=some (byte.toNat : Int))
    (writable : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1=some oldByte)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1 byte.toBitVec.toInt →
      current.zmms=d.zmms →
      current.regs={d.regs with rax := d.regs.rax+1,rcx := byte.toUInt64} →
      (∀ address, owned address → current.dmem.get? address=d.dmem.get? address) →
      returns stop post fuel ⟨current,base+(if d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 then 32 else 16)⟩) :
    returns stop post (fuel+5) ⟨d,base+16⟩ := by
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
  refine returns_step (outside 16 (by decide)) (reader_memcpy_fetch_16 base code) ?_
  simp_mmap_at
  simp [readable,Effects.All]
  refine returns_step (outside 20 (by decide)) (reader_memcpy_fetch_20 base code) ?_
  simp_mmap_at
  have low : byte.toUInt64.toBitVec.take 8=byte.toBitVec := by
    change (byte.toBitVec.setWidth 64).take 8=byte.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro index small
    simp [BitVec.take,small]
    omega
  simp only [Reg64s.get_low_W8,Reg64s.get64,low]
  simp [MachineData.store,writable,Effects.All]
  refine returns_step (outside 23 (by decide)) (reader_memcpy_fetch_23 base codeAfter) ?_
  simp_mmap_at
  refine returns_step (outside 27 (by decide)) (reader_memcpy_fetch_27 base codeAfter) ?_
  simp_mmap_at
  refine returns_step (outside 30 (by decide)) (reader_memcpy_fetch_30 base codeAfter) ?_
  simp_mmap_at
  have equal : d.regs.rdx.toBitVec-(1#64+d.regs.rax.toBitVec)=0#64 ↔
      d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 := by
    rw [bv_sub_zero_nat]
    constructor
    · intro number
      exact (BitVec.eq_of_toNat_eq number).trans (BitVec.add_comm _ _)
    · intro word
      exact congrArg BitVec.toNat (word.trans (BitVec.add_comm _ _))
  simp only [equal]
  by_cases last : d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1
  · simp only [last,↓reduceIte,Effects.All,show (30+2 : Int64)=32 by rfl]
    rw [show (32 : Int64)=(if d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 then 32 else 16)
      from (ite_eq_left last).symm]
    apply resume
    · rfl
    · rfl
    · change {d.regs with rax := 1+d.regs.rax,rcx := byte.toUInt64}=_
      rw [UInt64.add_comm 1 d.regs.rax]
    · exact frame
  · simp only [last,↓reduceIte,Effects.All]
    rw [show (16 : Int64)=(if d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 then 32 else 16)
      from (ite_eq_right last).symm]
    apply resume
    · rfl
    · rfl
    · change {d.regs with rax := 1+d.regs.rax,rcx := byte.toUInt64}=_
      rw [UInt64.add_comm 1 d.regs.rax]
    · exact frame

end Mochi.Machine.Mread
