import MochiMread.ChunkFetch
import MochiMread.AdviceStep

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The four actual mapping-table loads prepare the next madvise syscall arguments. -/
theorem put_slice_chunk_advice_map_args_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (descriptor address length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[576,581,584,588] → base+.ofNat offset≠stop)
    (slot : Mem.loadInt data.dmem
      (data.regs.rbp.toBitVec+data.regs.r10.toBitVec*8#64) 8=some (descriptor.toNat : Int))
    (pointer : Mem.loadInt data.dmem descriptor.toBitVec 8=some (address.toNat : Int))
    (size : Mem.loadInt data.dmem (descriptor.toBitVec+8#64) 8=some (length.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 28,rdi := address,rsi := length} →
      runsWith execute stop post fuel ⟨current,base+593⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+576⟩ := by
  refine runsWith_reader_scalar_step executor (outside 576 (by decide))
    (put_slice_chunk_scalar_fetch_576 _ base code) ?_
  simp_mmap_at
  have indexedAddress :
      (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨Width.W64⟩
        {base := some (RegOrRip.reg Reg64.rbp),idx := some ⟨Reg64.r10,Width.W64⟩}
        data.regs (base+576...base+(576+5)))=
          data.regs.rbp.toBitVec+data.regs.r10.toBitVec*8#64 := by
    have computed := AddrExpr.zeroExtend_interp_sib (L := ⟨fun _ => -1⟩)
      Reg64.rbp Reg64.r10 0 data.regs (base+576...base+(576+5))
    change (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨Width.W64⟩
      {base := some (RegOrRip.reg Reg64.rbp),idx := some ⟨Reg64.r10,Width.W64⟩}
      data.regs (base+576...base+(576+5)))=
        data.regs.rbp.toBitVec+data.regs.r10.toBitVec*8#64+0#64 at computed
    simpa only [BitVec.add_zero] using computed
  rw [indexedAddress]
  simp only [slot,Effects.All]
  have pointerBits : BitVec.ofInt 64 (descriptor.toNat : Int)=descriptor.toBitVec := by simp
  rw [pointerBits]
  refine runsWith_reader_scalar_step executor (outside 581 (by decide))
    (put_slice_chunk_scalar_fetch_581 _ base code) ?_
  simp_mmap_at
  simp only [pointer,Effects.All]
  have addressBits : BitVec.ofInt 64 (address.toNat : Int)=address.toBitVec := by simp
  rw [addressBits]
  refine runsWith_reader_scalar_step executor (outside 584 (by decide))
    (put_slice_chunk_scalar_fetch_584 _ base code) ?_
  simp_mmap_at
  simp only [size,Effects.All]
  have lengthBits : BitVec.ofInt 64 (length.toNat : Int)=length.toBitVec := by simp
  rw [lengthBits]
  refine runsWith_reader_scalar_step executor (outside 588 (by decide))
    (put_slice_chunk_scalar_fetch_588 _ base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
