import MochiMread.FlushR8Complete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual PUSH saves the full native register word in its writable stack slot. -/
theorem die3_push_r12_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+0≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith (optionalCpuEngine errorCpu) stop post fuel
      ⟨nearCallData data (Int64.ofBitVec data.regs.r12.toBitVec),base+2⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+1) ⟨data,base+0⟩ := by
  refine die3_extra_exec data base stop 0 _ fuel post (by decide) code outside
    (die3_fetch_0 data.dmem base code) ?_
  simp_mmap_at
  simp only [MachineData.store,Width.bytesv,Width.bytes,slot,Effects.All]
  simpa only [nearCallData,eqCallData,Int64.sub_add_cancel,Int64.toBitVec_ofBitVec,Int64.add_assoc,
    show (0+2 : Int64)=2 by rfl,
    show (8 : UInt64).toBitVec=8#64 by rfl] using resume

/-- The actual PUSH saves the full native register word in its writable stack slot. -/
theorem die3_push_rbp_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+8≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith (optionalCpuEngine errorCpu) stop post fuel
      ⟨nearCallData data (Int64.ofBitVec data.regs.rbp.toBitVec),base+9⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+1) ⟨data,base+8⟩ := by
  refine die3_extra_exec data base stop 8 _ fuel post (by decide) code outside
    (die3_fetch_8 data.dmem base code) ?_
  simp_mmap_at
  simp only [MachineData.store,Width.bytesv,Width.bytes,slot,Effects.All]
  simpa only [nearCallData,eqCallData,Int64.sub_add_cancel,Int64.toBitVec_ofBitVec,Int64.add_assoc,
    show (8+1 : Int64)=9 by rfl,
    show (8 : UInt64).toBitVec=8#64 by rfl] using resume

/-- The actual PUSH saves the full native register word in its writable stack slot. -/
theorem die3_push_rbx_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+11≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith (optionalCpuEngine errorCpu) stop post fuel
      ⟨nearCallData data (Int64.ofBitVec data.regs.rbx.toBitVec),base+12⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+1) ⟨data,base+11⟩ := by
  refine die3_extra_exec data base stop 11 _ fuel post (by decide) code outside
    (die3_fetch_11 data.dmem base code) ?_
  simp_mmap_at
  simp only [MachineData.store,Width.bytesv,Width.bytes,slot,Effects.All]
  simpa only [nearCallData,eqCallData,Int64.sub_add_cancel,Int64.toBitVec_ofBitVec,Int64.add_assoc,
    show (11+1 : Int64)=12 by rfl,
    show (8 : UInt64).toBitVec=8#64 by rfl] using resume

end Mochi.Machine.Mread
