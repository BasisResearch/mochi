module

public import MochiMmap.EqCode
public import MochiMmap.Execute

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_fetch_0 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem base = some
      { size := 4, kind := Kind.endbr64 } := by
  simpa [fetchD] using (fetchWith_of_loaded_at decodeD hc 0 (by decide) (by rfl))

theorem eq_fetch_4 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 4) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.sub (RegOrMem.reg (Reg.low .rsp .W64)) (Operand.imm (ConstExpr.int64 40)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 4 (by decide) (by rfl)

theorem eq_fetch_8 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 8) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .rax .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rdi .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 8 (by decide) (by rfl)

theorem eq_fetch_11 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 11) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .r11 .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rsi .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 11 (by decide) (by rfl)

theorem eq_fetch_14 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 14) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .r8 .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rdx .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 14 (by decide) (by rfl)

theorem eq_fetch_17 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 17) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .r9 .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rcx .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 17 (by decide) (by rfl)

theorem eq_fetch_20 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 20) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W8
                    (Operation.cmp
                      (RegOrMem.mem { base := some (RegOrRip.reg .rdi), idx := none, disp := ConstExpr.int64 7 })
                      (Operand.imm (ConstExpr.int64 (-2))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 20 (by decide) (by rfl)

theorem eq_fetch_24 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 24) = some
      { size := 6, kind := Kind.branch (some .nz) (base + 232) } := by
  apply fetchWith_of_loaded_at decodeD hc 24 (by decide)
  change some (⟨6, .branch (some .nz) ((base + 24) + 6 + (202))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_30 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 30) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .r10 .W64))
                      (Operand.regOrMem
                        (RegOrMem.mem
                          { base := some (RegOrRip.reg .rax), idx := none, disp := ConstExpr.int64 16 })))) } := by
  exact fetchWith_of_loaded_at decodeD hc 30 (by decide) (by rfl)

theorem eq_fetch_34 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 34) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .rax .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .r8 .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 34 (by decide) (by rfl)

theorem eq_fetch_37 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 37) = some
      { size := 7,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov (RegOrMem.reg (Reg.low .rdx .W64)) (Operand.imm (ConstExpr.int64 (-1))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 37 (by decide) (by rfl)

theorem eq_fetch_44 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 44) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.shr
                      (RegOrMem.reg (Reg.low .rax .W64))
                      (ShiftCountExpr.imm8 (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 44 (by decide) (by rfl)

theorem eq_fetch_47 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 47) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W32
                    (Operation.and (RegOrMem.reg (Reg.low .r8 .W32)) (Operand.imm (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 47 (by decide) (by rfl)

theorem eq_fetch_51 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 51) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .r8 .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .r11 .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 51 (by decide) (by rfl)

theorem eq_fetch_54 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 54) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmovcc
                      .z
                      (Reg.low .rax .W64)
                      (RegOrMem.reg (Reg.low .rdx .W64)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 54 (by decide) (by rfl)

theorem eq_fetch_58 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 58) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.shr
                      (RegOrMem.reg (Reg.low .r8 .W64))
                      (ShiftCountExpr.imm8 (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 58 (by decide) (by rfl)

theorem eq_fetch_61 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 61) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W32
                    (Operation.and (RegOrMem.reg (Reg.low .r11 .W32)) (Operand.imm (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 61 (by decide) (by rfl)

theorem eq_fetch_65 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 65) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .rcx .W64))
                      (Operand.regOrMem
                        (RegOrMem.mem
                          { base := some (RegOrRip.reg .r10), idx := none, disp := ConstExpr.int64 8 })))) } := by
  exact fetchWith_of_loaded_at decodeD hc 65 (by decide) (by rfl)

theorem eq_fetch_69 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 69) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmovcc
                      .z
                      (Reg.low .r8 .W64)
                      (RegOrMem.reg (Reg.low .rdx .W64)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 69 (by decide) (by rfl)

theorem eq_fetch_73 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 73) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmp
                      (RegOrMem.reg (Reg.low .rcx .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .r8 .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 73 (by decide) (by rfl)

theorem eq_fetch_76 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 76) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmovcc
                      .be
                      (Reg.low .r8 .W64)
                      (RegOrMem.reg (Reg.low .rcx .W64)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 76 (by decide) (by rfl)

theorem eq_fetch_80 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 80) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.sub
                      (RegOrMem.reg (Reg.low .rcx .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .r8 .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 80 (by decide) (by rfl)

theorem eq_fetch_83 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 83) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmp
                      (RegOrMem.reg (Reg.low .rcx .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rax .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 83 (by decide) (by rfl)

theorem eq_fetch_86 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 86) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmovcc
                      .a
                      (Reg.low .rcx .W64)
                      (RegOrMem.reg (Reg.low .rax .W64)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 86 (by decide) (by rfl)

theorem eq_fetch_90 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 90) = some
      { size := 5,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W8
                    (Operation.cmp
                      (RegOrMem.mem { base := some (RegOrRip.reg .r9), idx := none, disp := ConstExpr.int64 7 })
                      (Operand.imm (ConstExpr.int64 (-8))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 90 (by decide) (by rfl)

theorem eq_fetch_95 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 95) = some
      { size := 6, kind := Kind.branch (some .nz) (base + 304) } := by
  apply fetchWith_of_loaded_at decodeD hc 95 (by decide)
  change some (⟨6, .branch (some .nz) ((base + 95) + 6 + (203))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_101 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 101) = some
      { size := 2,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W32
                    (Operation.xor
                      (RegOrMem.reg (Reg.low .rax .W32))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rax .W32))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 101 (by decide) (by rfl)

theorem eq_fetch_103 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 103) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmp
                      (RegOrMem.mem { base := some (RegOrRip.reg .r9), idx := none, disp := ConstExpr.int64 8 })
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rcx .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 103 (by decide) (by rfl)

theorem eq_fetch_107 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 107) = some
      { size := 2, kind := Kind.branch (some .nz) (base + 184) } := by
  apply fetchWith_of_loaded_at decodeD hc 107 (by decide)
  change some (⟨2, .branch (some .nz) ((base + 107) + 2 + (75))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_109 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 109) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.test
                      (RegOrMem.reg (Reg.low .rcx .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rcx .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 109 (by decide) (by rfl)

theorem eq_fetch_112 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 112) = some
      { size := 2, kind := Kind.branch (some .z) (base + 179) } := by
  apply fetchWith_of_loaded_at decodeD hc 112 (by decide)
  change some (⟨2, .branch (some .z) ((base + 112) + 2 + (65))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_114 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 114) = some
      { size := 5,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W8
                    (Operation.cmp
                      (RegOrMem.mem { base := some (RegOrRip.reg .r9), idx := none, disp := ConstExpr.int64 7 })
                      (Operand.imm (ConstExpr.int64 (-8))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 114 (by decide) (by rfl)

theorem eq_fetch_119 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 119) = some
      { size := 6, kind := Kind.branch (some .nz) (base + 384) } := by
  apply fetchWith_of_loaded_at decodeD hc 119 (by decide)
  change some (⟨6, .branch (some .nz) ((base + 119) + 6 + (259))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_125 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 125) = some
      { size := 2,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W32
                    (Operation.xor
                      (RegOrMem.reg (Reg.low .rax .W32))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rax .W32))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 125 (by decide) (by rfl)

theorem eq_fetch_127 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 127) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.lea
                      (Reg.low .rdx .W64)
                      { base := some (RegOrRip.reg .r10),
                        idx := some { reg := Reg64.r8, scale := Width.W8 },
                        disp := ConstExpr.int64 0 })) } := by
  exact fetchWith_of_loaded_at decodeD hc 127 (by decide) (by rfl)

theorem eq_fetch_131 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 131) = some
      { size := 2,
        kind := Kind.instruction (Instr.regular .W64 .W16 (Operation.nop 2)) } := by
  exact fetchWith_of_loaded_at decodeD hc 131 (by decide) (by rfl)

theorem eq_fetch_133 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 133) = some
      { size := 11,
        kind := Kind.instruction (Instr.regular .W64 .W16 (Operation.nop 11)) } := by
  exact fetchWith_of_loaded_at decodeD hc 133 (by decide) (by rfl)

theorem eq_fetch_144 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 144) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.lea
                      (Reg.low .rdi .W64)
                      { base := some (RegOrRip.reg .rax),
                        idx := some { reg := Reg64.r8, scale := Width.W8 },
                        disp := ConstExpr.int64 0 })) } := by
  exact fetchWith_of_loaded_at decodeD hc 144 (by decide) (by rfl)

theorem eq_fetch_148 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 148) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmp (RegOrMem.reg (Reg.low .rdi .W64)) (Operand.imm (ConstExpr.int64 15)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 148 (by decide) (by rfl)

theorem eq_fetch_152 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 152) = some
      { size := 2, kind := Kind.branch (some .a) (base + 192) } := by
  apply fetchWith_of_loaded_at decodeD hc 152 (by decide)
  change some (⟨2, .branch (some .a) ((base + 152) + 2 + (38))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_154 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 154) = some
      { size := 5,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W32
                    (Operation.movzx (w' := .W8)
                      (RegOrMem.reg (Reg.low .rsi .W32))
                      (RegOrMem.mem
                        { base := some (RegOrRip.reg .rax),
                          idx := some { reg := Reg64.rdx, scale := Width.W8 },
                          disp := ConstExpr.int64 16 }))) } := by
  exact fetchWith_of_loaded_at decodeD hc 154 (by decide) (by rfl)

theorem eq_fetch_159 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 159) = some
      { size := 5,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W8
                    (Operation.cmp
                      (RegOrMem.mem
                        { base := some (RegOrRip.reg .r9),
                          idx := some { reg := Reg64.rax, scale := Width.W8 },
                          disp := ConstExpr.int64 24 })
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rsi .W8))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 159 (by decide) (by rfl)

theorem eq_fetch_164 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 164) = some
      { size := 6, kind := Kind.branch (some .nz) (base + 376) } := by
  apply fetchWith_of_loaded_at decodeD hc 164 (by decide)
  change some (⟨6, .branch (some .nz) ((base + 164) + 6 + (206))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_170 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 170) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.add (RegOrMem.reg (Reg.low .rax .W64)) (Operand.imm (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 170 (by decide) (by rfl)

theorem eq_fetch_174 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 174) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmp
                      (RegOrMem.reg (Reg.low .rcx .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rax .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 174 (by decide) (by rfl)

theorem eq_fetch_177 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 177) = some
      { size := 2, kind := Kind.branch (some .nz) (base + 144) } := by
  apply fetchWith_of_loaded_at decodeD hc 177 (by decide)
  change some (⟨2, .branch (some .nz) ((base + 177) + 2 + (-35))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_179 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 179) = some
      { size := 5,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W32
                    (Operation.mov (RegOrMem.reg (Reg.low .rax .W32)) (Operand.imm (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 179 (by decide) (by rfl)

theorem eq_fetch_184 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 184) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.add (RegOrMem.reg (Reg.low .rsp .W64)) (Operand.imm (ConstExpr.int64 40)))) } := by
  exact fetchWith_of_loaded_at decodeD hc 184 (by decide) (by rfl)

theorem eq_fetch_188 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 188) = some
      { size := 1,
        kind := Kind.instruction (Instr.regular .W64 .W64 (Operation.ret)) } := by
  exact fetchWith_of_loaded_at decodeD hc 188 (by decide) (by rfl)

theorem eq_fetch_189 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 189) = some
      { size := 3,
        kind := Kind.instruction (Instr.regular .W64 .W32 (Operation.nop 3)) } := by
  exact fetchWith_of_loaded_at decodeD hc 189 (by decide) (by rfl)

theorem eq_fetch_192 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 192) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.cmp
                      (RegOrMem.reg (Reg.low .rax .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rcx .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 192 (by decide) (by rfl)

theorem eq_fetch_195 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 195) = some
      { size := 2, kind := Kind.branch (some .z) (base + 179) } := by
  apply fetchWith_of_loaded_at decodeD hc 195 (by decide)
  change some (⟨2, .branch (some .z) ((base + 195) + 2 + (-18))⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem eq_fetch_197 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 197) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low .rdx .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rcx .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 197 (by decide) (by rfl)

theorem eq_fetch_200 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 200) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.add
                      (RegOrMem.reg (Reg.low .rdi .W64))
                      (Operand.regOrMem
                        (RegOrMem.mem
                          { base := some (RegOrRip.reg .r10), idx := none, disp := ConstExpr.int64 0 })))) } := by
  exact fetchWith_of_loaded_at decodeD hc 200 (by decide) (by rfl)

theorem eq_fetch_203 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 203) = some
      { size := 5,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.lea
                      (Reg.low .rsi .W64)
                      { base := some (RegOrRip.reg .r9),
                        idx := some { reg := Reg64.rax, scale := Width.W8 },
                        disp := ConstExpr.int64 24 })) } := by
  exact fetchWith_of_loaded_at decodeD hc 203 (by decide) (by rfl)

theorem eq_fetch_208 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec eqPrefixBytes) :
    fetchD mem (base + 208) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    .W64
                    .W64
                    (Operation.sub
                      (RegOrMem.reg (Reg.low .rdx .W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low .rax .W64))))) } := by
  exact fetchWith_of_loaded_at decodeD hc 208 (by decide) (by rfl)

end Mochi.Machine.Mmap
