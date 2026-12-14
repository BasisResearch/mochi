import MochiMread.PutCharEntry
import MochiMmap.Lea

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual first LEA computes the incremented buffer length. -/
theorem put_char_increment_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) (outside : base+19 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdx+1} →
      runsWith execute stop post fuel ⟨current,base+23⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+19⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_char_fetch_19 data.dmem base code) ?_
  rw [lea64_all]
  simp only [base_address,Reg64s.get64,BitVec.setWidth_eq,MachineData.setReg,
    Reg64s.set_low_W64,Reg64s.set64,show (Int64.ofNat 4 : Int64)=4 by rfl,
    Int64.add_assoc,show (19+4 : Int64)=23 by rfl]
  apply resume
  · rfl
  · rfl
  · rfl

/-- The actual RIP-relative LEA supplies the output-buffer address. -/
theorem put_char_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) (outside : base+23 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := UInt64.ofBitVec (base+2121216).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+30⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+23⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_char_fetch_23 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+23)+Int64.ofNat 7)+2121186=base+2121216 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (23+7 : Int64)=30 by rfl]
  exact resume _ rfl rfl rfl

/-- The real character store writes the low argument byte at the current buffer index. -/
theorem put_char_store_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) (outside : base+30 ≠ stop)
    (writable : Mem.loadInt data.dmem (data.regs.r8+data.regs.rdx).toBitVec 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.r8+data.regs.rdx).toBitVec 1
        (data.regs.r9.toBitVec.take 8).toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+34⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+30⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_char_fetch_30 data.dmem base code) ?_
  simp_mmap_at
  have address : data.regs.r8.toBitVec+data.regs.rdx.toBitVec=(data.regs.r8+data.regs.rdx).toBitVec := rfl
  rw [address]
  simp only [Reg64s.get_low_W8,Reg64s.get64,MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

/-- The real count store writes the computed complete qword. -/
theorem put_char_count_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) (outside : base+34 ≠ stop)
    (writable : Mem.loadInt data.dmem (base+2121184).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2121184).toBitVec 8 data.regs.rax.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+41⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+34⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_char_fetch_34 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+34#64+7#64+2121143#64=(base+2121184).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121184 : Int64).toBitVec=2121184#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

/-- The actual normal RET preserves the final byte/count memory and caller frame. -/
theorem put_char_return_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) (outside : base+41 ≠ stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 1 ⟨data,base+41⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_char_fetch_41 data.dmem base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

end Mochi.Machine.Mread.Syscall
