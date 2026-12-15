import MochiMread.PutSliceFlushFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual count load and capacity comparison select the flush entry exactly at a full pending buffer. -/
theorem put_slice_buffer_dispatch_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (pending : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[257,264,271,278] → base+Int64.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some (pending.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := pending,r10 := UInt64.ofBitVec (base+2119808).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+(if pending.toNat=65536 then 392 else 280)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+257⟩ := by
  refine runsWith_reader_scalar_step executor (outside 257 (by decide))
    (put_slice_small_scalar_fetch_257 _ base code) ?_
  simp_mmap_at
  have countAddress : base.toBitVec+257#64+7#64+2119512#64=(base+2119776).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119776 : Int64).toBitVec=2119776#64 by rfl,BitVec.add_assoc]
    rfl
  rw [countAddress]
  simp only [count,Effects.All]
  have pendingBits : BitVec.ofInt 64 (pending.toNat : Int)=pending.toBitVec := by simp
  rw [pendingBits]
  refine runsWith_reader_scalar_step executor (outside 264 (by decide))
    (put_slice_small_scalar_fetch_264 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 271 (by decide))
    (put_slice_small_scalar_fetch_271 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 278 (by decide))
    (put_slice_small_scalar_fetch_278 _ base code) ?_
  simp_mmap_at
  have equal : pending.toBitVec-65536#64=0#64 ↔ pending.toNat=65536 := by
    rw [bv_sub_zero_nat]
    rfl
  by_cases full : pending.toNat=65536
  all_goals
    simp only [equal,full,↓reduceIte,Effects.All]
    have next := resume
    simp only [full,↓reduceIte] at next
    apply next
    · rfl
    · rfl
    · change {data.regs with rdx := pending,r10 := UInt64.ofBitVec (base.toBitVec+264#64+7#64+2119537#64)}=_
      have bufferAddress : base.toBitVec+264#64+7#64+2119537#64=(base+2119808).toBitVec := by
        simp only [Int64.toBitVec_add,show (2119808 : Int64).toBitVec=2119808#64 by rfl,BitVec.add_assoc]
        rfl
      rw [bufferAddress]

/-- The real remaining-length SUB selects the caller epilogue or the next source/flush guard. -/
theorem put_slice_remainder_dispatch_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+348≠stop ∧ base+351≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := data.regs.r9-data.regs.rcx} →
      runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r9=data.regs.rcx then 631 else 357)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+348⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_small_scalar_fetch_348 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_small_scalar_fetch_351 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.r9.toBitVec-data.regs.rcx.toBitVec=0#64 ↔ data.regs.r9=data.regs.rcx := by
    rw [bv_sub_zero_nat]
    exact UInt64.toNat_inj
  simp only [equal]
  by_cases finished : data.regs.r9=data.regs.rcx
  all_goals
    simp only [finished,↓reduceIte,Effects.All]
    have next := resume
    simp only [finished,↓reduceIte] at next
    apply next <;> rfl

end Mochi.Machine.Mread
