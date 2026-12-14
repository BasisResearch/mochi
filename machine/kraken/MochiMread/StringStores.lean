import MochiMread.StringCapacity

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The insertion prefix retains the old buffer index and advances count and source. -/
theorem put_string_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [48,51,55] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := data.regs.rdx
          rdx := data.regs.rdx+1
          r8 := data.regs.r8+1 } →
      runsWith execute stop post fuel ⟨current,base+59⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+48⟩ := by
  refine runsWith_reader_scalar_step executor (outside 48 (by decide))
    (put_string_fetch_48 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 51 (by decide))
    (put_string_fetch_51 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 55 (by decide))
    (put_string_fetch_55 data.dmem base code) ?_
  simp_mmap_at
  refine resume _ rfl rfl ?_
  simp only [UInt64.add_comm]

/-- The real indexed store writes exactly the retained low character byte. -/
theorem put_string_store_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+59 ≠ stop)
    (writable : Mem.loadInt data.dmem (data.regs.r10+data.regs.rax).toBitVec 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.r10+data.regs.rax).toBitVec 1
        (data.regs.r9.toBitVec.take 8).toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+63⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+59⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_string_fetch_59 data.dmem base code) ?_
  simp_mmap_at
  have address : data.regs.r10.toBitVec+data.regs.rax.toBitVec=(data.regs.r10+data.regs.rax).toBitVec := rfl
  rw [address]
  simp only [Reg64s.get_low_W8,Reg64s.get64,MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

/-- The next source byte is zero-extended into the complete saved-character register. -/
theorem put_string_next_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (byte : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+63 ≠ stop)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := byte.toUInt64} →
      runsWith execute stop post fuel ⟨current,base+67⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+63⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_string_fetch_63 data.dmem base code) ?_
  simp_mmap_at
  simp only [readable,Effects.All]
  have bits : BitVec.ofInt 8 (byte.toNat : Int)=byte.toBitVec := by simp
  rw [bits]
  exact resume _ rfl rfl rfl

/-- The full count word is updated from the actual incremented RDX register. -/
theorem put_string_count_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+67 ≠ stop)
    (writable : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2121616).toBitVec 8 data.regs.rdx.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+74⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+67⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_string_fetch_67 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+67#64+7#64+2121542#64=(base+2121616).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121616 : Int64).toBitVec=2121616#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_advance_exec
#print axioms Mochi.Machine.Mread.put_string_store_exec
#print axioms Mochi.Machine.Mread.put_string_next_exec
#print axioms Mochi.Machine.Mread.put_string_count_exec
