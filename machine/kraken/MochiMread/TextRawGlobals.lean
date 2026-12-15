import MochiMread.TextRawSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

theorem text_raw_global_414_exec (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+414≠stop)
    (readable : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := value} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+421⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+414⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside
    (text_fill_fetch_414 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+414#64+7#64+2113459#64=(base+2113880).toBitVec := by
    simp only [Int64.toBitVec_add,show (2113880 : Int64).toBitVec=2113880#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [readable,Effects.All]
  have bits : BitVec.ofInt 64 (value.toNat : Int)=value.toBitVec := by simp
  rw [bits]
  apply resume
  all_goals rfl

theorem text_raw_global_421_exec (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+421≠stop)
    (readable : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := value} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+428⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+421⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside
    (text_fill_fetch_421 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+421#64+7#64+2113444#64=(base+2113872).toBitVec := by
    simp only [Int64.toBitVec_add,show (2113872 : Int64).toBitVec=2113872#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [readable,Effects.All]
  have bits : BitVec.ofInt 64 (value.toNat : Int)=value.toBitVec := by simp
  rw [bits]
  apply resume
  all_goals rfl

end Mochi.Machine.Mread
