import MochiMread.PutSliceLargePendingNumber

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The large path reads its actual pending-count word. -/
theorem put_slice_large_pending_load_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (pending : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+664≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some (pending.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := pending} →
      runsWith execute stop post fuel ⟨current,base+671⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+664⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_large_scalar_fetch_664 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+664#64+7#64+2119105#64=(base+2119776).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119776 : Int64).toBitVec=2119776#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [count,Effects.All]
  have bits : BitVec.ofInt 64 (pending.toNat : Int)=pending.toBitVec := by simp
  rw [bits]
  exact resume _ rfl rfl rfl

/-- The actual large-path LEA selects the beginning of the pending buffer. -/
theorem put_slice_large_pending_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+671≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2119808).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+678⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+671⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_large_scalar_fetch_671 _ base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+671)+Int64.ofNat 7)+2119130=base+2119808 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (671+7 : Int64)=678 by rfl]
  exact resume _ rfl rfl rfl

/-- The actual pending-count test selects a write or the empty-buffer jump. -/
theorem put_slice_large_pending_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[678,683,686] → base+.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := 1} →
      runsWith execute stop post fuel ⟨current,base+(if data.regs.rdx.toNat=0 then 688 else 704)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+678⟩ := by
  refine runsWith_reader_scalar_step executor (outside 678 (by decide))
    (put_slice_large_scalar_fetch_678 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 683 (by decide))
    (put_slice_large_scalar_fetch_683 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 686 (by decide))
    (put_slice_large_scalar_fetch_686 _ base code) ?_
  simp_mmap_at
  have zero : data.regs.rdx.toBitVec=0#64 ↔ data.regs.rdx.toNat=0 := by
    constructor
    · intro equality
      exact congrArg BitVec.toNat equality
    · intro equality
      exact BitVec.eq_of_toNat_eq equality
  simp only [BitVec.and_self,zero]
  by_cases empty : data.regs.rdx.toNat=0
  all_goals
    simp only [empty,↓reduceIte,Effects.All]
    have next := resume
    simp only [empty,↓reduceIte] at next
    exact next _ rfl rfl rfl

end Mochi.Machine.Mread
