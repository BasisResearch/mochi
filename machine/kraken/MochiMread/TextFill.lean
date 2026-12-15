import MochiMread.TextWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_fill_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+2)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 2 (by decide) (by rfl)

theorem text_fill_cpu_2 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+2⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ ⟨data,base+2⟩ := by
  have fetched := text_fill_fetch_2 data.dmem base code
  have current := text_scalar_executor.scalar data (base+2) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_11 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+11)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (384))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 11 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+11)+6+Int64.ofInt (367))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_11 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+11⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (384))⟩ ⟨data,base+11⟩ := by
  have fetched := text_fill_fetch_11 data.dmem base code
  have current := text_scalar_executor.scalar data (base+11) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_17 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+17)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 137438953471))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 17 (by decide) (by rfl)

theorem text_fill_cpu_17 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+17⟩=
      instruction ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 137438953471))))⟩ ⟨data,base+17⟩ := by
  have fetched := text_fill_fetch_17 data.dmem base code
  have current := text_scalar_executor.scalar data (base+17) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_27 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+27)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 27 (by decide) (by rfl)

theorem text_fill_cpu_27 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+27⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+27⟩ := by
  have fetched := text_fill_fetch_27 data.dmem base code
  have current := text_scalar_executor.scalar data (base+27) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_30 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 37))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 30 (by decide) (by rfl)

theorem text_fill_cpu_30 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+30⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 37))))⟩ ⟨data,base+30⟩ := by
  have fetched := text_fill_fetch_30 data.dmem base code
  have current := text_scalar_executor.scalar data (base+30) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_34 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+34)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.and
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 34 (by decide) (by rfl)

theorem text_fill_cpu_34 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+34⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.and
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+34⟩ := by
  have fetched := text_fill_fetch_34 data.dmem base code
  have current := text_scalar_executor.scalar data (base+34) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_37 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+37)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 33554431))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 37 (by decide) (by rfl)

theorem text_fill_cpu_37 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+37⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 33554431))))⟩ ⟨data,base+37⟩ := by
  have fetched := text_fill_fetch_37 data.dmem base code
  have current := text_scalar_executor.scalar data (base+37) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_44 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+44)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 44 (by decide) (by rfl)

theorem text_fill_cpu_44 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+44⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ ⟨data,base+44⟩ := by
  have fetched := text_fill_fetch_44 data.dmem base code
  have current := text_scalar_executor.scalar data (base+44) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_48 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+48)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 48 (by decide) (by rfl)

theorem text_fill_cpu_48 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+48⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+48⟩ := by
  have fetched := text_fill_fetch_48 data.dmem base code
  have current := text_scalar_executor.scalar data (base+48) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_53 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+53)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 53 (by decide) (by rfl)

theorem text_fill_cpu_53 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+53⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+53⟩ := by
  have fetched := text_fill_fetch_53 data.dmem base code
  have current := text_scalar_executor.scalar data (base+53) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_56 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+56)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) (base+Int64.ofInt (414))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 56 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) ((base+56)+6+Int64.ofInt (352))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_56 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+56⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) (base+Int64.ofInt (414))⟩ ⟨data,base+56⟩ := by
  have fetched := text_fill_fetch_56 data.dmem base code
  have current := text_scalar_executor.scalar data (base+56) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_62 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+62)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113811 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 62 (by decide) (by rfl)

theorem text_fill_cpu_62 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+62⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113811 }))))⟩ ⟨data,base+62⟩ := by
  have fetched := text_fill_fetch_62 data.dmem base code
  have current := text_scalar_executor.scalar data (base+62) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_69 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+69)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 69 (by decide) (by rfl)

theorem text_fill_cpu_69 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+69⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+69⟩ := by
  have fetched := text_fill_fetch_69 data.dmem base code
  have current := text_scalar_executor.scalar data (base+69) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_72 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+72)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 72 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+72)+6+Int64.ofInt (364))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_72 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+72⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ ⟨data,base+72⟩ := by
  have fetched := text_fill_fetch_72 data.dmem base code
  have current := text_scalar_executor.scalar data (base+72) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_78 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+78)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 78 (by decide) (by rfl)

theorem text_fill_cpu_78 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+78⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+78⟩ := by
  have fetched := text_fill_fetch_78 data.dmem base code
  have current := text_scalar_executor.scalar data (base+78) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_82 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+82)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 82 (by decide) (by rfl)

theorem text_fill_cpu_82 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+82⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+82⟩ := by
  have fetched := text_fill_fetch_82 data.dmem base code
  have current := text_scalar_executor.scalar data (base+82) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_85 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+85)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 85 (by decide) (by rfl)

theorem text_fill_cpu_85 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+85⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ ⟨data,base+85⟩ := by
  have fetched := text_fill_fetch_85 data.dmem base code
  have current := text_scalar_executor.scalar data (base+85) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_88 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+88)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 88 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+88)+6+Int64.ofInt (348))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_88 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+88⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ ⟨data,base+88⟩ := by
  have fetched := text_fill_fetch_88 data.dmem base code
  have current := text_scalar_executor.scalar data (base+88) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_94 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+94)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117883 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 94 (by decide) (by rfl)

theorem text_fill_cpu_94 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+94⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117883 }))))⟩ ⟨data,base+94⟩ := by
  have fetched := text_fill_fetch_94 data.dmem base code
  have current := text_scalar_executor.scalar data (base+94) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_101 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+101)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 101 (by decide) (by rfl)

theorem text_fill_cpu_101 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+101⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+101⟩ := by
  have fetched := text_fill_fetch_101 data.dmem base code
  have current := text_scalar_executor.scalar data (base+101) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+104)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117873 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 104 (by decide) (by rfl)

theorem text_fill_cpu_104 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+104⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117873 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+104⟩ := by
  have fetched := text_fill_fetch_104 data.dmem base code
  have current := text_scalar_executor.scalar data (base+104) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_111 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+111)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 111 (by decide) (by rfl)

theorem text_fill_cpu_111 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+111⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ ⟨data,base+111⟩ := by
  have fetched := text_fill_fetch_111 data.dmem base code
  have current := text_scalar_executor.scalar data (base+111) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_117 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+117)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (186))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 117 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) ((base+117)+2+Int64.ofInt (67))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_117 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+117⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (186))⟩ ⟨data,base+117⟩ := by
  have fetched := text_fill_fetch_117 data.dmem base code
  have current := text_scalar_executor.scalar data (base+117) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_119 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+119)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 119 (by decide) (by rfl)

theorem text_fill_cpu_119 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+119⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))⟩ ⟨data,base+119⟩ := by
  have fetched := text_fill_fetch_119 data.dmem base code
  have current := text_scalar_executor.scalar data (base+119) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_122 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+122)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117862 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 122 (by decide) (by rfl)

theorem text_fill_cpu_122 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+122⟩=
      instruction ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117862 })
      (Operand.imm (ConstExpr.int64 0))))⟩ ⟨data,base+122⟩ := by
  have fetched := text_fill_fetch_122 data.dmem base code
  have current := text_scalar_executor.scalar data (base+122) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_130 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+130)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rbx) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117879 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 130 (by decide) (by rfl)

theorem text_fill_cpu_130 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+130⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rbx) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117879 }))⟩ ⟨data,base+130⟩ := by
  have fetched := text_fill_fetch_130 data.dmem base code
  have current := text_scalar_executor.scalar data (base+130) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_137 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+137)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 137 (by decide) (by rfl)

theorem text_fill_cpu_137 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+137⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ ⟨data,base+137⟩ := by
  have fetched := text_fill_fetch_137 data.dmem base code
  have current := text_scalar_executor.scalar data (base+137) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_142 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+142)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (175))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 142 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+142)+2+Int64.ofInt (31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_142 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+142⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (175))⟩ ⟨data,base+142⟩ := by
  have fetched := text_fill_fetch_142 data.dmem base code
  have current := text_scalar_executor.scalar data (base+142) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_144 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+144)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem
          { base := some (RegOrRip.reg (Reg64.rbx)),
            idx := some { reg := Reg64.r8, scale := Width.W64 },
            disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 144 (by decide) (by rfl)

theorem text_fill_cpu_144 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+144⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem
          { base := some (RegOrRip.reg (Reg64.rbx)),
            idx := some { reg := Reg64.r8, scale := Width.W64 },
            disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+144⟩ := by
  have fetched := text_fill_fetch_144 data.dmem base code
  have current := text_scalar_executor.scalar data (base+144) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_148 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+148)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 148 (by decide) (by rfl)

theorem text_fill_cpu_148 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+148⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+148⟩ := by
  have fetched := text_fill_fetch_148 data.dmem base code
  have current := text_scalar_executor.scalar data (base+148) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_151 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+151)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 151 (by decide) (by rfl)

theorem text_fill_cpu_151 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+151⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 8 }))))⟩ ⟨data,base+151⟩ := by
  have fetched := text_fill_fetch_151 data.dmem base code
  have current := text_scalar_executor.scalar data (base+151) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_155 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+155)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 155 (by decide) (by rfl)

theorem text_fill_cpu_155 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+155⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28))))⟩ ⟨data,base+155⟩ := by
  have fetched := text_fill_fetch_155 data.dmem base code
  have current := text_scalar_executor.scalar data (base+155) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_162 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+162)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 162 (by decide) (by rfl)

theorem text_fill_cpu_162 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+162⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+162⟩ := by
  have fetched := text_fill_fetch_162 data.dmem base code
  have current := text_scalar_executor.scalar data (base+162) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_166 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+166)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117819 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 166 (by decide) (by rfl)

theorem text_fill_cpu_166 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+166⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117819 }))))⟩ ⟨data,base+166⟩ := by
  have fetched := text_fill_fetch_166 data.dmem base code
  have current := text_scalar_executor.scalar data (base+166) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_173 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+173)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (144))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 173 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+173)+2+Int64.ofInt (-31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_173 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+173⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (144))⟩ ⟨data,base+173⟩ := by
  have fetched := text_fill_fetch_173 data.dmem base code
  have current := text_scalar_executor.scalar data (base+173) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_175 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+175)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117798 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 175 (by decide) (by rfl)

theorem text_fill_cpu_175 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+175⟩=
      instruction ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117798 })
      (Operand.imm (ConstExpr.int64 0))))⟩ ⟨data,base+175⟩ := by
  have fetched := text_fill_fetch_175 data.dmem base code
  have current := text_scalar_executor.scalar data (base+175) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_186 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+186)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113679 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 186 (by decide) (by rfl)

theorem text_fill_cpu_186 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+186⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113679 }))))⟩ ⟨data,base+186⟩ := by
  have fetched := text_fill_fetch_186 data.dmem base code
  have current := text_scalar_executor.scalar data (base+186) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_193 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+193)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2118040 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 193 (by decide) (by rfl)

theorem text_fill_cpu_193 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+193⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2118040 }))⟩ ⟨data,base+193⟩ := by
  have fetched := text_fill_fetch_193 data.dmem base code
  have current := text_scalar_executor.scalar data (base+193) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_200 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+200)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 200 (by decide) (by rfl)

theorem text_fill_cpu_200 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+200⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+200⟩ := by
  have fetched := text_fill_fetch_200 data.dmem base code
  have current := text_scalar_executor.scalar data (base+200) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_205 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+205)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 205 (by decide) (by rfl)

theorem text_fill_cpu_205 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+205⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ ⟨data,base+205⟩ := by
  have fetched := text_fill_fetch_205 data.dmem base code
  have current := text_scalar_executor.scalar data (base+205) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_208 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+208)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 208 (by decide) (by rfl)

theorem text_fill_cpu_208 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+208⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ ⟨data,base+208⟩ := by
  have fetched := text_fill_fetch_208 data.dmem base code
  have current := text_scalar_executor.scalar data (base+208) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_211 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+211)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 211 (by decide) (by rfl)

theorem text_fill_cpu_211 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+211⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+211⟩ := by
  have fetched := text_fill_fetch_211 data.dmem base code
  have current := text_scalar_executor.scalar data (base+211) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_214 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+214)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) (base+Int64.ofInt (267))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 214 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) ((base+214)+2+Int64.ofInt (51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_214 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+214⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) (base+Int64.ofInt (267))⟩ ⟨data,base+214⟩ := by
  have fetched := text_fill_fetch_214 data.dmem base code
  have current := text_scalar_executor.scalar data (base+214) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_216 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+216)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117985 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 216 (by decide) (by rfl)

theorem text_fill_cpu_216 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+216⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117985 }))))⟩ ⟨data,base+216⟩ := by
  have fetched := text_fill_fetch_216 data.dmem base code
  have current := text_scalar_executor.scalar data (base+216) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_223 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+223)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rax) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 2 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 223 (by decide) (by rfl)

theorem text_fill_cpu_223 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+223⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rax) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 2 }))⟩ ⟨data,base+223⟩ := by
  have fetched := text_fill_fetch_223 data.dmem base code
  have current := text_scalar_executor.scalar data (base+223) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_227 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+227)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rcx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 227 (by decide) (by rfl)

theorem text_fill_cpu_227 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+227⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rcx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 }))⟩ ⟨data,base+227⟩ := by
  have fetched := text_fill_fetch_227 data.dmem base code
  have current := text_scalar_executor.scalar data (base+227) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_231 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+231)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 231 (by decide) (by rfl)

theorem text_fill_cpu_231 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+231⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ ⟨data,base+231⟩ := by
  have fetched := text_fill_fetch_231 data.dmem base code
  have current := text_scalar_executor.scalar data (base+231) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_237 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+237)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) (base+Int64.ofInt (320))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 237 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) ((base+237)+2+Int64.ofInt (81))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_237 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+237⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) (base+Int64.ofInt (320))⟩ ⟨data,base+237⟩ := by
  have fetched := text_fill_fetch_237 data.dmem base code
  have current := text_scalar_executor.scalar data (base+237) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_239 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+239)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 239 (by decide) (by rfl)

theorem text_fill_cpu_239 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+239⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ ⟨data,base+239⟩ := by
  have fetched := text_fill_fetch_239 data.dmem base code
  have current := text_scalar_executor.scalar data (base+239) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_245 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+245)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) (base+Int64.ofInt (280))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 245 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) ((base+245)+2+Int64.ofInt (33))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_245 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+245⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) (base+Int64.ofInt (280))⟩ ⟨data,base+245⟩ := by
  have fetched := text_fill_fetch_245 data.dmem base code
  have current := text_scalar_executor.scalar data (base+245) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_247 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+247)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117954 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 247 (by decide) (by rfl)

theorem text_fill_cpu_247 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+247⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117954 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ ⟨data,base+247⟩ := by
  have fetched := text_fill_fetch_247 data.dmem base code
  have current := text_scalar_executor.scalar data (base+247) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_254 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+254)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 254 (by decide) (by rfl)

theorem text_fill_cpu_254 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+254⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+254⟩ := by
  have fetched := text_fill_fetch_254 data.dmem base code
  have current := text_scalar_executor.scalar data (base+254) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_258 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+258)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 258 (by decide) (by rfl)

theorem text_fill_cpu_258 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+258⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+258⟩ := by
  have fetched := text_fill_fetch_258 data.dmem base code
  have current := text_scalar_executor.scalar data (base+258) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_262 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+262)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 262 (by decide) (by rfl)

theorem text_fill_cpu_262 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+262⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ ⟨data,base+262⟩ := by
  have fetched := text_fill_fetch_262 data.dmem base code
  have current := text_scalar_executor.scalar data (base+262) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_265 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+265)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (216))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 265 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+265)+2+Int64.ofInt (-51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_265 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+265⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (216))⟩ ⟨data,base+265⟩ := by
  have fetched := text_fill_fetch_265 data.dmem base code
  have current := text_scalar_executor.scalar data (base+265) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_267 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+267)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 267 (by decide) (by rfl)

theorem text_fill_cpu_267 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+267⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ ⟨data,base+267⟩ := by
  have fetched := text_fill_fetch_267 data.dmem base code
  have current := text_scalar_executor.scalar data (base+267) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_273 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+273)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 273 (by decide) (by rfl)

theorem text_fill_cpu_273 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+273⟩=
      instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ ⟨data,base+273⟩ := by
  have fetched := text_fill_fetch_273 data.dmem base code
  have current := text_scalar_executor.scalar data (base+273) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_274 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+274)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 274 (by decide) (by rfl)

theorem text_fill_cpu_274 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+274⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ ⟨data,base+274⟩ := by
  have fetched := text_fill_fetch_274 data.dmem base code
  have current := text_scalar_executor.scalar data (base+274) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_286 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+286)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 286 (by decide) (by rfl)

theorem text_fill_cpu_286 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+286⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+286⟩ := by
  have fetched := text_fill_fetch_286 data.dmem base code
  have current := text_scalar_executor.scalar data (base+286) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_290 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+290)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 290 (by decide) (by rfl)

theorem text_fill_cpu_290 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+290⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ ⟨data,base+290⟩ := by
  have fetched := text_fill_fetch_290 data.dmem base code
  have current := text_scalar_executor.scalar data (base+290) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_294 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+294)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 2))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 294 (by decide) (by rfl)

theorem text_fill_cpu_294 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+294⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 2))))⟩ ⟨data,base+294⟩ := by
  have fetched := text_fill_fetch_294 data.dmem base code
  have current := text_scalar_executor.scalar data (base+294) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_298 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+298)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117903 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 298 (by decide) (by rfl)

theorem text_fill_cpu_298 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+298⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117903 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ ⟨data,base+298⟩ := by
  have fetched := text_fill_fetch_298 data.dmem base code
  have current := text_scalar_executor.scalar data (base+298) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_305 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+305)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 305 (by decide) (by rfl)

theorem text_fill_cpu_305 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+305⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))⟩ ⟨data,base+305⟩ := by
  have fetched := text_fill_fetch_305 data.dmem base code
  have current := text_scalar_executor.scalar data (base+305) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_311 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+311)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rcx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 311 (by decide) (by rfl)

theorem text_fill_cpu_311 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+311⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rcx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+311⟩ := by
  have fetched := text_fill_fetch_311 data.dmem base code
  have current := text_scalar_executor.scalar data (base+311) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_315 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+315)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (258))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 315 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+315)+2+Int64.ofInt (-59))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_315 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+315⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (258))⟩ ⟨data,base+315⟩ := by
  have fetched := text_fill_fetch_315 data.dmem base code
  have current := text_scalar_executor.scalar data (base+315) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_317 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+317)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 317 (by decide) (by rfl)

theorem text_fill_cpu_317 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+317⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ ⟨data,base+317⟩ := by
  have fetched := text_fill_fetch_317 data.dmem base code
  have current := text_scalar_executor.scalar data (base+317) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_320 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+320)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117913 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 320 (by decide) (by rfl)

theorem text_fill_cpu_320 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+320⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117913 }))⟩ ⟨data,base+320⟩ := by
  have fetched := text_fill_fetch_320 data.dmem base code
  have current := text_scalar_executor.scalar data (base+320) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_327 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+327)=some ⟨9,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 9))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 327 (by decide) (by rfl)

theorem text_fill_cpu_327 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+327⟩=
      instruction ⟨9,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 9))⟩ ⟨data,base+327⟩ := by
  have fetched := text_fill_fetch_327 data.dmem base code
  have current := text_scalar_executor.scalar data (base+327) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_336 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+336)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 336 (by decide) (by rfl)

theorem text_fill_cpu_336 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+336⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+336⟩ := by
  have fetched := text_fill_fetch_336 data.dmem base code
  have current := text_scalar_executor.scalar data (base+336) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_341 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+341)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 341 (by decide) (by rfl)

theorem text_fill_cpu_341 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+341⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+341⟩ := by
  have fetched := text_fill_fetch_341 data.dmem base code
  have current := text_scalar_executor.scalar data (base+341) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_344 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+344)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (361))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 344 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) ((base+344)+2+Int64.ofInt (15))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_344 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+344⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (361))⟩ ⟨data,base+344⟩ := by
  have fetched := text_fill_fetch_344 data.dmem base code
  have current := text_scalar_executor.scalar data (base+344) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_346 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+346)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 346 (by decide) (by rfl)

theorem text_fill_cpu_346 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+346⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+346⟩ := by
  have fetched := text_fill_fetch_346 data.dmem base code
  have current := text_scalar_executor.scalar data (base+346) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_349 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+349)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 349 (by decide) (by rfl)

theorem text_fill_cpu_349 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+349⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+349⟩ := by
  have fetched := text_fill_fetch_349 data.dmem base code
  have current := text_scalar_executor.scalar data (base+349) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_352 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+352)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (336))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 352 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+352)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_352 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+352⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (336))⟩ ⟨data,base+352⟩ := by
  have fetched := text_fill_fetch_352 data.dmem base code
  have current := text_scalar_executor.scalar data (base+352) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_354 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+354)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 354 (by decide) (by rfl)

theorem text_fill_cpu_354 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+354⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+354⟩ := by
  have fetched := text_fill_fetch_354 data.dmem base code
  have current := text_scalar_executor.scalar data (base+354) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_359 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+359)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (239))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 359 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+359)+2+Int64.ofInt (-122))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_359 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+359⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (239))⟩ ⟨data,base+359⟩ := by
  have fetched := text_fill_fetch_359 data.dmem base code
  have current := text_scalar_executor.scalar data (base+359) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_361 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+361)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 361 (by decide) (by rfl)

theorem text_fill_cpu_361 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+361⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ ⟨data,base+361⟩ := by
  have fetched := text_fill_fetch_361 data.dmem base code
  have current := text_scalar_executor.scalar data (base+361) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_363 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+363)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 363 (by decide) (by rfl)

theorem text_fill_cpu_363 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+363⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ ⟨data,base+363⟩ := by
  have fetched := text_fill_fetch_363 data.dmem base code
  have current := text_scalar_executor.scalar data (base+363) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_368 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+368)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 368 (by decide) (by rfl)

theorem text_fill_cpu_368 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+368⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ ⟨data,base+368⟩ := by
  have fetched := text_fill_fetch_368 data.dmem base code
  have current := text_scalar_executor.scalar data (base+368) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_373 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+373)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 373 (by decide) (by rfl)

theorem text_fill_cpu_373 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+373⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ ⟨data,base+373⟩ := by
  have fetched := text_fill_fetch_373 data.dmem base code
  have current := text_scalar_executor.scalar data (base+373) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_378 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+378)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (378))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 378 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+378)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_378 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+378⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (378))⟩ ⟨data,base+378⟩ := by
  have fetched := text_fill_fetch_378 data.dmem base code
  have current := text_scalar_executor.scalar data (base+378) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_380 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+380)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 4))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 380 (by decide) (by rfl)

theorem text_fill_cpu_380 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+380⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 4))⟩ ⟨data,base+380⟩ := by
  have fetched := text_fill_fetch_380 data.dmem base code
  have current := text_scalar_executor.scalar data (base+380) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_384 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+384)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 384 (by decide) (by rfl)

theorem text_fill_cpu_384 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+384⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))⟩ ⟨data,base+384⟩ := by
  have fetched := text_fill_fetch_384 data.dmem base code
  have current := text_scalar_executor.scalar data (base+384) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_389 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+389)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 389 (by decide) (by rfl)

theorem text_fill_cpu_389 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+389⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))))))⟩ ⟨data,base+389⟩ := by
  have fetched := text_fill_fetch_389 data.dmem base code
  have current := text_scalar_executor.scalar data (base+389) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_392 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+392)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-2365)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 392 (by decide) (by rfl)

theorem text_fill_cpu_392 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+392⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-2365)))))⟩ ⟨data,base+392⟩ := by
  have fetched := text_fill_fetch_392 data.dmem base code
  have current := text_scalar_executor.scalar data (base+392) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_397 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+397)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 397 (by decide) (by rfl)

theorem text_fill_cpu_397 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+397⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))⟩ ⟨data,base+397⟩ := by
  have fetched := text_fill_fetch_397 data.dmem base code
  have current := text_scalar_executor.scalar data (base+397) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_402 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+402)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 402 (by decide) (by rfl)

theorem text_fill_cpu_402 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+402⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+402⟩ := by
  have fetched := text_fill_fetch_402 data.dmem base code
  have current := text_scalar_executor.scalar data (base+402) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_406 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+406)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 406 (by decide) (by rfl)

theorem text_fill_cpu_406 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+406⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ ⟨data,base+406⟩ := by
  have fetched := text_fill_fetch_406 data.dmem base code
  have current := text_scalar_executor.scalar data (base+406) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_408 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+408)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (62))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 408 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+408)+6+Int64.ofInt (-352))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_408 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+408⟩=
      instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (62))⟩ ⟨data,base+408⟩ := by
  have fetched := text_fill_fetch_408 data.dmem base code
  have current := text_scalar_executor.scalar data (base+408) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_414 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+414)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113459 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 414 (by decide) (by rfl)

theorem text_fill_cpu_414 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+414⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113459 }))))⟩ ⟨data,base+414⟩ := by
  have fetched := text_fill_fetch_414 data.dmem base code
  have current := text_scalar_executor.scalar data (base+414) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_421 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+421)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113444 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 421 (by decide) (by rfl)

theorem text_fill_cpu_421 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+421⟩=
      instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113444 }))))⟩ ⟨data,base+421⟩ := by
  have fetched := text_fill_fetch_421 data.dmem base code
  have current := text_scalar_executor.scalar data (base+421) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_428 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+428)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 428 (by decide) (by rfl)

theorem text_fill_cpu_428 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+428⟩=
      instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ ⟨data,base+428⟩ := by
  have fetched := text_fill_fetch_428 data.dmem base code
  have current := text_scalar_executor.scalar data (base+428) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_432 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+432)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 432 (by decide) (by rfl)

theorem text_fill_cpu_432 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+432⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+432⟩ := by
  have fetched := text_fill_fetch_432 data.dmem base code
  have current := text_scalar_executor.scalar data (base+432) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_437 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+437)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (-1568))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 437 (by decide)
  change some (⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+437)+5+Int64.ofInt (-2010))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_fill_cpu_437 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+437⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (-1568))⟩ ⟨data,base+437⟩ := by
  have fetched := text_fill_fetch_437 data.dmem base code
  have current := text_scalar_executor.scalar data (base+437) _ fetched
  simpa only [stepWith,fetched] using current

theorem text_fill_fetch_442 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+442)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-3119)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 442 (by decide) (by rfl)

theorem text_fill_cpu_442 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+442⟩=
      instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-3119)))))⟩ ⟨data,base+442⟩ := by
  have fetched := text_fill_fetch_442 data.dmem base code
  have current := text_scalar_executor.scalar data (base+442) _ fetched
  simpa only [stepWith,fetched] using current

end Mochi.Machine.Mread
