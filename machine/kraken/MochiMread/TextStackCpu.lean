import MochiMread.TextRejectedByte
import MochiMread.TextNativeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Stack instructions use their checked extended scalar effects after preceding decoders reject the opcode. -/
theorem text_stack_cpu (data : MachineData) (pc : Int64) (byte : UInt8) (decoded : Decoded)
    (opcode : byte∈[0x55,0x53,0x5b,0x5d]) (first : data.dmem.get? pc.toBitVec=some byte)
    (fetched : fetchWith decodeErrorScalar data.dmem pc=some decoded) :
    optionalCpuEngine textCpu ⟨data,pc⟩=instruction decoded ⟨data,pc⟩ := by
  have scalar := text_stack_fill_fetch_reject data.dmem pc byte opcode first
  have division := text_stack_divide_fetch_reject data.dmem pc byte opcode first
  have string := text_stack_string_fetch_reject data.dmem pc byte opcode first
  have noSyscall : Syscall.fetch data.dmem pc=false := by
    unfold Syscall.fetch
    rw [first]
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at opcode
    rcases opcode with rfl | rfl | rfl | rfl <;> rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,pc⟩=stepWith fetchFillScalar ⟨data,pc⟩ := by
    apply step_fill_using_scalar
    all_goals
      rw [first]
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at opcode
      rcases opcode with rfl | rfl | rfl | rfl <;> decide
  have ordinary : stepReader ⟨data,pc⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  have original : stringCpu ⟨data,pc⟩=some (.unimplemented "unsupported instruction bytes") := by
    simp only [stringCpu,scalarFallbackCpu,kernelCpu,scalar,division,noSyscall,
      Bool.false_eq_true,↓reduceIte,ordinary,stepWith,string]
  simp only [textCpu,spanErrorCpu,errorCpu,unsupportedFallbackCpu,original,
    optionalCpuEngine,stepWith,fetched]
  rcases decoded with ⟨size,kind⟩
  cases kind <;> rfl

theorem text_stack_cpu_0 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+0⟩=
      instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ ⟨data,base+0⟩ := by
  apply text_stack_cpu data (base+0) 85 _ (by decide)
  · simpa only [Int64.toBitVec_add,show (0 : Int64).toBitVec=0#64 by rfl,
      show readerPutTextBytes[0]! =(85 : UInt8) by rfl] using code 0 (by decide)
  · exact text_native_error_fetch_0 data.dmem base code

theorem text_stack_cpu_1 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+1⟩=
      instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ ⟨data,base+1⟩ := by
  apply text_stack_cpu data (base+1) 83 _ (by decide)
  · simpa only [Int64.toBitVec_add,show (1 : Int64).toBitVec=1#64 by rfl,
      show readerPutTextBytes[1]! =(83 : UInt8) by rfl] using code 1 (by decide)
  · exact text_native_error_fetch_1 data.dmem base code

theorem text_stack_cpu_271 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+271⟩=
      instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ ⟨data,base+271⟩ := by
  apply text_stack_cpu data (base+271) 91 _ (by decide)
  · simpa only [Int64.toBitVec_add,show (271 : Int64).toBitVec=271#64 by rfl,
      show readerPutTextBytes[271]! =(91 : UInt8) by rfl] using code 271 (by decide)
  · exact text_native_error_fetch_271 data.dmem base code

theorem text_stack_cpu_272 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+272⟩=
      instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ ⟨data,base+272⟩ := by
  apply text_stack_cpu data (base+272) 93 _ (by decide)
  · simpa only [Int64.toBitVec_add,show (272 : Int64).toBitVec=272#64 by rfl,
      show readerPutTextBytes[272]! =(93 : UInt8) by rfl] using code 272 (by decide)
  · exact text_native_error_fetch_272 data.dmem base code

theorem text_stack_cpu_435 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+435⟩=
      instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ ⟨data,base+435⟩ := by
  apply text_stack_cpu data (base+435) 91 _ (by decide)
  · simpa only [Int64.toBitVec_add,show (435 : Int64).toBitVec=435#64 by rfl,
      show readerPutTextBytes[435]! =(91 : UInt8) by rfl] using code 435 (by decide)
  · exact text_native_error_fetch_435 data.dmem base code

theorem text_stack_cpu_436 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+436⟩=
      instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ ⟨data,base+436⟩ := by
  apply text_stack_cpu data (base+436) 93 _ (by decide)
  · simpa only [Int64.toBitVec_add,show (436 : Int64).toBitVec=436#64 by rfl,
      show readerPutTextBytes[436]! =(93 : UInt8) by rfl] using code 436 (by decide)
  · exact text_native_error_fetch_436 data.dmem base code

end Mochi.Machine.Mread
