import MochiMread.NumberEntry
import MochiMmap.Lea

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual RIP-relative load reads the complete pending output count. -/
theorem put_number_count_load_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+131 ≠ stop)
    (readable : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := count} →
      runsWith execute stop post fuel ⟨current,base+138⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+131⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_131 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+131#64+7#64+2121318#64=(base+2121456).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121456 : Int64).toBitVec=2121456#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [readable,Effects.All]
  have bits : BitVec.ofInt 64 (count.toNat : Int)=count.toBitVec := by simp
  rw [bits]
  exact resume _ rfl rfl rfl

/-- The indexed LEA selects the last generated scratch digit. -/
theorem put_number_source_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+138 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.rsp+data.regs.rcx-32} →
      runsWith execute stop post fuel ⟨current,base+143⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+138⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_138 data.dmem base code) ?_
  simp_mmap_at
  refine resume _ rfl rfl ?_
  have offset : data.regs.rsp+data.regs.rcx+18446744073709551584=data.regs.rsp+data.regs.rcx-32 := by
    apply UInt64.toBitVec_inj.mp
    change (data.regs.rsp.toBitVec+data.regs.rcx.toBitVec)+18446744073709551584#64=
      (data.regs.rsp.toBitVec+data.regs.rcx.toBitVec)-32#64
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (fun value : BitVec 64 => (data.regs.rsp.toBitVec+data.regs.rcx.toBitVec)+value) (by decide)
  simp only [offset]

/-- The actual second LEA selects the scratch sentinel immediately before its first byte. -/
theorem put_number_sentinel_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+143 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r10 := data.regs.rsp-33} →
      runsWith execute stop post fuel ⟨current,base+148⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+143⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_143 data.dmem base code) ?_
  simp_mmap_at
  refine resume _ rfl rfl ?_
  have offset : data.regs.rsp+18446744073709551583=data.regs.rsp-33 := by
    apply UInt64.toBitVec_inj.mp
    change data.regs.rsp.toBitVec+18446744073709551583#64=data.regs.rsp.toBitVec-33#64
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (fun value : BitVec 64 => data.regs.rsp.toBitVec+value) (by decide)
  simp only [offset]

/-- The emitted RIP-relative LEA computes the actual output-buffer base. -/
theorem put_number_buffer_pointer_raw_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+148 ≠ stop)
    (resume : runsWith execute stop post fuel
      ⟨{data with regs := {data.regs with rbx := UInt64.ofBitVec (base+2121488).toBitVec}},base+155⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+148⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_148 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+148)+Int64.ofNat 7)+2121333=base+2121488 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simpa only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (148+7 : Int64)=155 by decide] using resume

/-- The emitted RIP-relative LEA computes the actual output-buffer base. -/
theorem put_number_buffer_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+148 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbx := UInt64.ofBitVec (base+2121488).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+155⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+148⟩ := by
  apply put_number_buffer_pointer_raw_exec execute executor data base stop fuel post code outside
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_count_load_exec
#print axioms Mochi.Machine.Mread.put_number_source_pointer_exec
#print axioms Mochi.Machine.Mread.put_number_sentinel_exec
#print axioms Mochi.Machine.Mread.put_number_buffer_pointer_raw_exec
#print axioms Mochi.Machine.Mread.put_number_buffer_pointer_exec
