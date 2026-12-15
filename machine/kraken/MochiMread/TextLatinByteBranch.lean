import MochiMread.TextLatinBounds
import MochiMread.TextBoundaries

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

theorem text_latin_byte_load_exec (data : MachineData) (base stop : Int64)
    (byte : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+239≠stop)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := byte.toUInt64} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+243⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+239⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_239 data.dmem base code) ?_
  simp_mmap_at
  simp only [readable,Effects.All]
  have bits : BitVec.ofInt 8 (byte.toNat : Int)=byte.toBitVec := by simp
  rw [bits]
  exact resume _ rfl rfl rfl

theorem text_latin_byte_branch_exec (data : MachineData) (base stop : Int64)
    (byte : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+239≠stop ∧ base+243≠stop ∧ base+245≠stop)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := byte.toUInt64} →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if byte<0x80 then 247 else 280)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+3) ⟨data,base+239⟩ := by
  refine text_latin_byte_load_exec data base stop byte (fuel+2) post code outside.1 readable ?_
  intro loaded memory vectors registers
  have loadedCode : BytesAt loaded.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  rw [runsWith,if_neg outside.2.1,text_string_cpu_243 loaded base loadedCode]
  simp_mmap_at
  intro auxiliary
  refine runsWith_reader_scalar_step text_scalar_executor outside.2.2
    (text_fill_fetch_245 loaded.dmem base loadedCode) ?_
  simp_mmap_at
  simp only [registers,Reg64s.get64,Reg64s.get_low_W8,BitVec.and_self,
    show byte.toUInt64.toBitVec.take 8=byte.toBitVec by simp [BitVec.take,BitVec.extractLsb'],
    show byte.toUInt64.toBitVec.setWidth 8=byte.toBitVec by simp]
  have bit := text_latin_sign_bit byte
  by_cases ascii : byte<0x80
  · simp only [ascii,not_true_eq_false,decide_false] at bit
    simp only [bit,ascii,ite_true,Bool.false_eq_true,↓reduceIte,Effects.All,show Int64.ofNat 2=(2 : Int64) by rfl,
      Int64.add_assoc,show (245+2 : Int64)=247 by rfl]
    have next := resume
    simp only [ascii,ite_true,ite_false] at next
    apply next
    all_goals first | exact memory | exact vectors | exact registers | rfl
  · simp only [ascii,not_false_eq_true,decide_true] at bit
    simp only [bit,ascii,ite_false,Bool.false_eq_true,↓reduceIte,Effects.All,show Int64.ofInt 280=(280 : Int64) by rfl]
    have next := resume
    simp only [ascii,ite_true,ite_false] at next
    apply next
    all_goals first | exact memory | exact vectors | exact registers | rfl

end Mochi.Machine.Mread
