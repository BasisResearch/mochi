import MochiMread.TextBoundaries

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Exact CPU dispatch and native instruction effects at every original put_text boundary. -/
structure TextInstructionTable (data : MachineData) (base : Int64) : Prop where
  instruction_0 : optionalCpuEngine textCpu ⟨data,base+0⟩=
    instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ ⟨data,base+0⟩
  instruction_1 : optionalCpuEngine textCpu ⟨data,base+1⟩=
    instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ ⟨data,base+1⟩
  instruction_2 : optionalCpuEngine textCpu ⟨data,base+2⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ ⟨data,base+2⟩
  bit_6 : optionalCpuEngine textCpu ⟨data,base+6⟩=textBitTestInstruction ⟨data,base+6⟩
  instruction_11 : optionalCpuEngine textCpu ⟨data,base+11⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (384))⟩ ⟨data,base+11⟩
  instruction_17 : optionalCpuEngine textCpu ⟨data,base+17⟩=
    instruction ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 137438953471))))⟩ ⟨data,base+17⟩
  instruction_27 : optionalCpuEngine textCpu ⟨data,base+27⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+27⟩
  instruction_30 : optionalCpuEngine textCpu ⟨data,base+30⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 37))))⟩ ⟨data,base+30⟩
  instruction_34 : optionalCpuEngine textCpu ⟨data,base+34⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.and
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+34⟩
  instruction_37 : optionalCpuEngine textCpu ⟨data,base+37⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 33554431))))⟩ ⟨data,base+37⟩
  instruction_44 : optionalCpuEngine textCpu ⟨data,base+44⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ ⟨data,base+44⟩
  instruction_48 : optionalCpuEngine textCpu ⟨data,base+48⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+48⟩
  instruction_53 : optionalCpuEngine textCpu ⟨data,base+53⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+53⟩
  instruction_56 : optionalCpuEngine textCpu ⟨data,base+56⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) (base+Int64.ofInt (414))⟩ ⟨data,base+56⟩
  instruction_62 : optionalCpuEngine textCpu ⟨data,base+62⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113811 }))))⟩ ⟨data,base+62⟩
  instruction_69 : optionalCpuEngine textCpu ⟨data,base+69⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+69⟩
  instruction_72 : optionalCpuEngine textCpu ⟨data,base+72⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ ⟨data,base+72⟩
  instruction_78 : optionalCpuEngine textCpu ⟨data,base+78⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+78⟩
  instruction_82 : optionalCpuEngine textCpu ⟨data,base+82⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+82⟩
  instruction_85 : optionalCpuEngine textCpu ⟨data,base+85⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ ⟨data,base+85⟩
  instruction_88 : optionalCpuEngine textCpu ⟨data,base+88⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ ⟨data,base+88⟩
  instruction_94 : optionalCpuEngine textCpu ⟨data,base+94⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117883 }))))⟩ ⟨data,base+94⟩
  instruction_101 : optionalCpuEngine textCpu ⟨data,base+101⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+101⟩
  instruction_104 : optionalCpuEngine textCpu ⟨data,base+104⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117873 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+104⟩
  instruction_111 : optionalCpuEngine textCpu ⟨data,base+111⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ ⟨data,base+111⟩
  instruction_117 : optionalCpuEngine textCpu ⟨data,base+117⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (186))⟩ ⟨data,base+117⟩
  instruction_119 : optionalCpuEngine textCpu ⟨data,base+119⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))⟩ ⟨data,base+119⟩
  instruction_122 : optionalCpuEngine textCpu ⟨data,base+122⟩=
    instruction ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117862 })
      (Operand.imm (ConstExpr.int64 0))))⟩ ⟨data,base+122⟩
  instruction_130 : optionalCpuEngine textCpu ⟨data,base+130⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rbx) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117879 }))⟩ ⟨data,base+130⟩
  instruction_137 : optionalCpuEngine textCpu ⟨data,base+137⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ ⟨data,base+137⟩
  instruction_142 : optionalCpuEngine textCpu ⟨data,base+142⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (175))⟩ ⟨data,base+142⟩
  instruction_144 : optionalCpuEngine textCpu ⟨data,base+144⟩=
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
            disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+144⟩
  instruction_148 : optionalCpuEngine textCpu ⟨data,base+148⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+148⟩
  instruction_151 : optionalCpuEngine textCpu ⟨data,base+151⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 8 }))))⟩ ⟨data,base+151⟩
  instruction_155 : optionalCpuEngine textCpu ⟨data,base+155⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28))))⟩ ⟨data,base+155⟩
  syscall_160 : textCpu ⟨data,base+160⟩=none
  instruction_162 : optionalCpuEngine textCpu ⟨data,base+162⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+162⟩
  instruction_166 : optionalCpuEngine textCpu ⟨data,base+166⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117819 }))))⟩ ⟨data,base+166⟩
  instruction_173 : optionalCpuEngine textCpu ⟨data,base+173⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (144))⟩ ⟨data,base+173⟩
  instruction_175 : optionalCpuEngine textCpu ⟨data,base+175⟩=
    instruction ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117798 })
      (Operand.imm (ConstExpr.int64 0))))⟩ ⟨data,base+175⟩
  instruction_186 : optionalCpuEngine textCpu ⟨data,base+186⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113679 }))))⟩ ⟨data,base+186⟩
  instruction_193 : optionalCpuEngine textCpu ⟨data,base+193⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2118040 }))⟩ ⟨data,base+193⟩
  instruction_200 : optionalCpuEngine textCpu ⟨data,base+200⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+200⟩
  instruction_205 : optionalCpuEngine textCpu ⟨data,base+205⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ ⟨data,base+205⟩
  instruction_208 : optionalCpuEngine textCpu ⟨data,base+208⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ ⟨data,base+208⟩
  instruction_211 : optionalCpuEngine textCpu ⟨data,base+211⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+211⟩
  instruction_214 : optionalCpuEngine textCpu ⟨data,base+214⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) (base+Int64.ofInt (267))⟩ ⟨data,base+214⟩
  instruction_216 : optionalCpuEngine textCpu ⟨data,base+216⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117985 }))))⟩ ⟨data,base+216⟩
  instruction_223 : optionalCpuEngine textCpu ⟨data,base+223⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rax) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 2 }))⟩ ⟨data,base+223⟩
  instruction_227 : optionalCpuEngine textCpu ⟨data,base+227⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rcx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 }))⟩ ⟨data,base+227⟩
  instruction_231 : optionalCpuEngine textCpu ⟨data,base+231⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ ⟨data,base+231⟩
  instruction_237 : optionalCpuEngine textCpu ⟨data,base+237⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) (base+Int64.ofInt (320))⟩ ⟨data,base+237⟩
  instruction_239 : optionalCpuEngine textCpu ⟨data,base+239⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ ⟨data,base+239⟩
  instruction_243 : optionalCpuEngine textCpu ⟨data,base+243⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+243⟩
  instruction_245 : optionalCpuEngine textCpu ⟨data,base+245⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) (base+Int64.ofInt (280))⟩ ⟨data,base+245⟩
  instruction_247 : optionalCpuEngine textCpu ⟨data,base+247⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117954 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ ⟨data,base+247⟩
  instruction_254 : optionalCpuEngine textCpu ⟨data,base+254⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+254⟩
  instruction_258 : optionalCpuEngine textCpu ⟨data,base+258⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+258⟩
  instruction_262 : optionalCpuEngine textCpu ⟨data,base+262⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ ⟨data,base+262⟩
  instruction_265 : optionalCpuEngine textCpu ⟨data,base+265⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (216))⟩ ⟨data,base+265⟩
  instruction_267 : optionalCpuEngine textCpu ⟨data,base+267⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ ⟨data,base+267⟩
  instruction_271 : optionalCpuEngine textCpu ⟨data,base+271⟩=
    instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ ⟨data,base+271⟩
  instruction_272 : optionalCpuEngine textCpu ⟨data,base+272⟩=
    instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ ⟨data,base+272⟩
  instruction_273 : optionalCpuEngine textCpu ⟨data,base+273⟩=
    instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ ⟨data,base+273⟩
  instruction_274 : optionalCpuEngine textCpu ⟨data,base+274⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ ⟨data,base+274⟩
  instruction_280 : optionalCpuEngine textCpu ⟨data,base+280⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))⟩ ⟨data,base+280⟩
  instruction_283 : optionalCpuEngine textCpu ⟨data,base+283⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.or (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 (-64)))))⟩ ⟨data,base+283⟩
  instruction_286 : optionalCpuEngine textCpu ⟨data,base+286⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+286⟩
  instruction_290 : optionalCpuEngine textCpu ⟨data,base+290⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ ⟨data,base+290⟩
  instruction_294 : optionalCpuEngine textCpu ⟨data,base+294⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 2))))⟩ ⟨data,base+294⟩
  instruction_298 : optionalCpuEngine textCpu ⟨data,base+298⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117903 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ ⟨data,base+298⟩
  instruction_305 : optionalCpuEngine textCpu ⟨data,base+305⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))⟩ ⟨data,base+305⟩
  instruction_308 : optionalCpuEngine textCpu ⟨data,base+308⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.or (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 (-128)))))⟩ ⟨data,base+308⟩
  instruction_311 : optionalCpuEngine textCpu ⟨data,base+311⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rcx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+311⟩
  instruction_315 : optionalCpuEngine textCpu ⟨data,base+315⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (258))⟩ ⟨data,base+315⟩
  instruction_317 : optionalCpuEngine textCpu ⟨data,base+317⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ ⟨data,base+317⟩
  instruction_320 : optionalCpuEngine textCpu ⟨data,base+320⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117913 }))⟩ ⟨data,base+320⟩
  instruction_327 : optionalCpuEngine textCpu ⟨data,base+327⟩=
    instruction ⟨9,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 9))⟩ ⟨data,base+327⟩
  instruction_336 : optionalCpuEngine textCpu ⟨data,base+336⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ ⟨data,base+336⟩
  syscall_339 : textCpu ⟨data,base+339⟩=none
  instruction_341 : optionalCpuEngine textCpu ⟨data,base+341⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+341⟩
  instruction_344 : optionalCpuEngine textCpu ⟨data,base+344⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (361))⟩ ⟨data,base+344⟩
  instruction_346 : optionalCpuEngine textCpu ⟨data,base+346⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+346⟩
  instruction_349 : optionalCpuEngine textCpu ⟨data,base+349⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ ⟨data,base+349⟩
  instruction_352 : optionalCpuEngine textCpu ⟨data,base+352⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (336))⟩ ⟨data,base+352⟩
  instruction_354 : optionalCpuEngine textCpu ⟨data,base+354⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ ⟨data,base+354⟩
  instruction_359 : optionalCpuEngine textCpu ⟨data,base+359⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (239))⟩ ⟨data,base+359⟩
  instruction_361 : optionalCpuEngine textCpu ⟨data,base+361⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ ⟨data,base+361⟩
  instruction_363 : optionalCpuEngine textCpu ⟨data,base+363⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ ⟨data,base+363⟩
  instruction_368 : optionalCpuEngine textCpu ⟨data,base+368⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ ⟨data,base+368⟩
  instruction_373 : optionalCpuEngine textCpu ⟨data,base+373⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ ⟨data,base+373⟩
  syscall_376 : textCpu ⟨data,base+376⟩=none
  instruction_378 : optionalCpuEngine textCpu ⟨data,base+378⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (378))⟩ ⟨data,base+378⟩
  instruction_380 : optionalCpuEngine textCpu ⟨data,base+380⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 4))⟩ ⟨data,base+380⟩
  instruction_384 : optionalCpuEngine textCpu ⟨data,base+384⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))⟩ ⟨data,base+384⟩
  instruction_389 : optionalCpuEngine textCpu ⟨data,base+389⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))))))⟩ ⟨data,base+389⟩
  instruction_392 : optionalCpuEngine textCpu ⟨data,base+392⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-2365)))))⟩ ⟨data,base+392⟩
  instruction_397 : optionalCpuEngine textCpu ⟨data,base+397⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))⟩ ⟨data,base+397⟩
  instruction_402 : optionalCpuEngine textCpu ⟨data,base+402⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ ⟨data,base+402⟩
  instruction_406 : optionalCpuEngine textCpu ⟨data,base+406⟩=
    instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ ⟨data,base+406⟩
  instruction_408 : optionalCpuEngine textCpu ⟨data,base+408⟩=
    instruction ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (62))⟩ ⟨data,base+408⟩
  instruction_414 : optionalCpuEngine textCpu ⟨data,base+414⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113459 }))))⟩ ⟨data,base+414⟩
  instruction_421 : optionalCpuEngine textCpu ⟨data,base+421⟩=
    instruction ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113444 }))))⟩ ⟨data,base+421⟩
  instruction_428 : optionalCpuEngine textCpu ⟨data,base+428⟩=
    instruction ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ ⟨data,base+428⟩
  instruction_432 : optionalCpuEngine textCpu ⟨data,base+432⟩=
    instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ ⟨data,base+432⟩
  instruction_435 : optionalCpuEngine textCpu ⟨data,base+435⟩=
    instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ ⟨data,base+435⟩
  instruction_436 : optionalCpuEngine textCpu ⟨data,base+436⟩=
    instruction ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ ⟨data,base+436⟩
  instruction_437 : optionalCpuEngine textCpu ⟨data,base+437⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (-1568))⟩ ⟨data,base+437⟩
  instruction_442 : optionalCpuEngine textCpu ⟨data,base+442⟩=
    instruction ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-3119)))))⟩ ⟨data,base+442⟩

theorem text_instruction_table (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) : TextInstructionTable data base := by
  constructor
  · exact text_stack_cpu_0 data base code
  · exact text_stack_cpu_1 data base code
  · exact text_fill_cpu_2 data base code
  · simpa only [show Int64.ofNat 6=(6 : Int64) by rfl] using text_bit_cpu data base code
  · exact text_fill_cpu_11 data base code
  · exact text_fill_cpu_17 data base code
  · exact text_fill_cpu_27 data base code
  · exact text_fill_cpu_30 data base code
  · exact text_fill_cpu_34 data base code
  · exact text_fill_cpu_37 data base code
  · exact text_fill_cpu_44 data base code
  · exact text_fill_cpu_48 data base code
  · exact text_fill_cpu_53 data base code
  · exact text_fill_cpu_56 data base code
  · exact text_fill_cpu_62 data base code
  · exact text_fill_cpu_69 data base code
  · exact text_fill_cpu_72 data base code
  · exact text_fill_cpu_78 data base code
  · exact text_fill_cpu_82 data base code
  · exact text_fill_cpu_85 data base code
  · exact text_fill_cpu_88 data base code
  · exact text_fill_cpu_94 data base code
  · exact text_fill_cpu_101 data base code
  · exact text_fill_cpu_104 data base code
  · exact text_fill_cpu_111 data base code
  · exact text_fill_cpu_117 data base code
  · exact text_fill_cpu_119 data base code
  · exact text_fill_cpu_122 data base code
  · exact text_fill_cpu_130 data base code
  · exact text_fill_cpu_137 data base code
  · exact text_fill_cpu_142 data base code
  · exact text_fill_cpu_144 data base code
  · exact text_fill_cpu_148 data base code
  · exact text_fill_cpu_151 data base code
  · exact text_fill_cpu_155 data base code
  · exact text_syscall_cpu_160 data base code
  · exact text_fill_cpu_162 data base code
  · exact text_fill_cpu_166 data base code
  · exact text_fill_cpu_173 data base code
  · exact text_fill_cpu_175 data base code
  · exact text_fill_cpu_186 data base code
  · exact text_fill_cpu_193 data base code
  · exact text_fill_cpu_200 data base code
  · exact text_fill_cpu_205 data base code
  · exact text_fill_cpu_208 data base code
  · exact text_fill_cpu_211 data base code
  · exact text_fill_cpu_214 data base code
  · exact text_fill_cpu_216 data base code
  · exact text_fill_cpu_223 data base code
  · exact text_fill_cpu_227 data base code
  · exact text_fill_cpu_231 data base code
  · exact text_fill_cpu_237 data base code
  · exact text_fill_cpu_239 data base code
  · exact text_string_cpu_243 data base code
  · exact text_fill_cpu_245 data base code
  · exact text_fill_cpu_247 data base code
  · exact text_fill_cpu_254 data base code
  · exact text_fill_cpu_258 data base code
  · exact text_fill_cpu_262 data base code
  · exact text_fill_cpu_265 data base code
  · exact text_fill_cpu_267 data base code
  · exact text_stack_cpu_271 data base code
  · exact text_stack_cpu_272 data base code
  · exact text_fill_cpu_273 data base code
  · exact text_fill_cpu_274 data base code
  · exact text_extra_cpu_280 data base code
  · exact text_extra_cpu_283 data base code
  · exact text_fill_cpu_286 data base code
  · exact text_fill_cpu_290 data base code
  · exact text_fill_cpu_294 data base code
  · exact text_fill_cpu_298 data base code
  · exact text_fill_cpu_305 data base code
  · exact text_extra_cpu_308 data base code
  · exact text_fill_cpu_311 data base code
  · exact text_fill_cpu_315 data base code
  · exact text_fill_cpu_317 data base code
  · exact text_fill_cpu_320 data base code
  · exact text_fill_cpu_327 data base code
  · exact text_fill_cpu_336 data base code
  · exact text_syscall_cpu_339 data base code
  · exact text_fill_cpu_341 data base code
  · exact text_fill_cpu_344 data base code
  · exact text_fill_cpu_346 data base code
  · exact text_fill_cpu_349 data base code
  · exact text_fill_cpu_352 data base code
  · exact text_fill_cpu_354 data base code
  · exact text_fill_cpu_359 data base code
  · exact text_fill_cpu_361 data base code
  · exact text_fill_cpu_363 data base code
  · exact text_fill_cpu_368 data base code
  · exact text_fill_cpu_373 data base code
  · exact text_syscall_cpu_376 data base code
  · exact text_fill_cpu_378 data base code
  · exact text_fill_cpu_380 data base code
  · exact text_fill_cpu_384 data base code
  · exact text_fill_cpu_389 data base code
  · exact text_fill_cpu_392 data base code
  · exact text_fill_cpu_397 data base code
  · exact text_fill_cpu_402 data base code
  · exact text_fill_cpu_406 data base code
  · exact text_fill_cpu_408 data base code
  · exact text_fill_cpu_414 data base code
  · exact text_fill_cpu_421 data base code
  · exact text_fill_cpu_428 data base code
  · exact text_fill_cpu_432 data base code
  · exact text_stack_cpu_435 data base code
  · exact text_stack_cpu_436 data base code
  · exact text_fill_cpu_437 data base code
  · exact text_fill_cpu_442 data base code

end Mochi.Machine.Mread
