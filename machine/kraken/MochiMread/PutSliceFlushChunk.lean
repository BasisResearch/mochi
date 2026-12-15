import MochiMread.PutSliceFlushDispatch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real unsigned conditional move selects the smaller of remaining input and physical buffer space. -/
theorem put_slice_chunk_word (pending length : UInt64) (short : pending.toNat<65536) :
    (if ¬(65536#64-pending.toBitVec).toNat<length.toNat ∧
        ¬(65536#64-pending.toBitVec)-length.toBitVec=0#64
      then length.toBitVec else 65536#64-pending.toBitVec)=
        BitVec.ofNat 64 (min length.toNat (65536-pending.toNat)) := by
  have remaining : (65536#64-pending.toBitVec).toNat=65536-pending.toNat := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat,UInt64.toNat_toBitVec]
    omega
  have equal : (65536#64-pending.toBitVec)-length.toBitVec=0#64 ↔
      65536-pending.toNat=length.toNat := by
    rw [bv_sub_zero_nat,remaining]
    rfl
  by_cases larger : length.toNat<65536-pending.toNat
  · have condition : ¬(65536#64-pending.toBitVec).toNat<length.toNat ∧
        ¬(65536#64-pending.toBitVec)-length.toBitVec=0#64 := by
      rw [remaining,equal]
      omega
    rw [ite_eq_left condition,Nat.min_eq_left (by omega)]
    simp
  · have condition : ¬(¬(65536#64-pending.toBitVec).toNat<length.toNat ∧
        ¬(65536#64-pending.toBitVec)-length.toBitVec=0#64) := by
      rw [remaining,equal]
      omega
    rw [ite_eq_right condition,Nat.min_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- All six native capacity instructions compute the exact minimum chunk before the actual copy loop. -/
theorem put_slice_chunk_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[280,285,292,295,298,302] → base+Int64.ofNat offset≠stop)
    (short : data.regs.rdx.toNat<65536)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rcx := UInt64.ofNat (min data.regs.r9.toNat (65536-data.regs.rdx.toNat)),
        r10 := UInt64.ofBitVec (base+2119808).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+304⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+280⟩ := by
  refine runsWith_reader_scalar_step executor (outside 280 (by decide))
    (put_slice_small_scalar_fetch_280 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 285 (by decide))
    (put_slice_small_scalar_fetch_285 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 292 (by decide))
    (put_slice_small_scalar_fetch_292 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 295 (by decide))
    (put_slice_small_scalar_fetch_295 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 298 (by decide))
    (put_slice_small_scalar_fetch_298 _ base code) ?_
  simp_mmap_at
  have selected := put_slice_chunk_word data.regs.rdx data.regs.r9 short
  simp only [Nat.not_lt,BitVec.toNat_sub,UInt64.toNat_toBitVec,
    show (65536#64).toNat=65536 by rfl] at selected
  rw [selected]
  refine runsWith_reader_scalar_step executor (outside 302 (by decide))
    (put_slice_small_scalar_fetch_302 _ base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · change {data.regs with
      rcx := UInt64.ofNat (min data.regs.r9.toNat (65536-data.regs.rdx.toNat)),
      r10 := UInt64.ofBitVec (base.toBitVec+285#64+7#64+2119516#64)}=_
    have bufferAddress : base.toBitVec+285#64+7#64+2119516#64=(base+2119808).toBitVec := by
      simp only [Int64.toBitVec_add,show (2119808 : Int64).toBitVec=2119808#64 by rfl,BitVec.add_assoc]
      rfl
    rw [bufferAddress]

end Mochi.Machine.Mread
