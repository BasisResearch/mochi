import MochiMmap.SliceCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_fetch_0 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+0) = some
      { size := 4, kind := Kind.endbr64 } := by
  exact fetchWith_of_loaded_at decodeE hc 0 (by decide) (by rfl)

theorem slice_fetch_4 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+4) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rax Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rdx Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 4 (by decide) (by rfl)

theorem slice_fetch_7 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+7) = some
      { size := 7,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov (RegOrMem.reg (Reg.low Reg64.rdx Width.W64)) (Operand.imm (ConstExpr.int64 (-1))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 7 (by decide) (by rfl)

theorem slice_fetch_14 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+14) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rcx Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rax Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 14 (by decide) (by rfl)

theorem slice_fetch_17 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+17) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.shr
                      (RegOrMem.reg (Reg.low Reg64.rcx Width.W64))
                      (ShiftCountExpr.imm8 (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeE hc 17 (by decide) (by rfl)

theorem slice_fetch_20 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+20) = some
      { size := 2,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W8
                    (Operation.test (RegOrMem.reg (Reg.low Reg64.rax Width.W8)) (Operand.imm (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeE hc 20 (by decide) (by rfl)

theorem slice_fetch_22 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+22) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rax Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rsi Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 22 (by decide) (by rfl)

theorem slice_fetch_25 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+25) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.cmovcc
                      (CondCode.z)
                      (Reg.low Reg64.rcx Width.W64)
                      (RegOrMem.reg (Reg.low Reg64.rdx Width.W64)))) } := by
  exact fetchWith_of_loaded_at decodeE hc 25 (by decide) (by rfl)

theorem slice_fetch_29 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+29) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.shr
                      (RegOrMem.reg (Reg.low Reg64.rax Width.W64))
                      (ShiftCountExpr.imm8 (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeE hc 29 (by decide) (by rfl)

theorem slice_fetch_32 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+32) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W32
                    (Operation.and (RegOrMem.reg (Reg.low Reg64.rsi Width.W32)) (Operand.imm (ConstExpr.int64 1)))) } := by
  exact fetchWith_of_loaded_at decodeE hc 32 (by decide) (by rfl)

theorem slice_fetch_35 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+35) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.cmovcc
                      (CondCode.z)
                      (Reg.low Reg64.rax Width.W64)
                      (RegOrMem.reg (Reg.low Reg64.rdx Width.W64)))) } := by
  exact fetchWith_of_loaded_at decodeE hc 35 (by decide) (by rfl)

theorem slice_fetch_39 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+39) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W8
                    (Operation.cmp
                      (RegOrMem.mem { base := some (RegOrRip.reg Reg64.rdi), idx := none, disp := ConstExpr.int64 7 })
                      (Operand.imm (ConstExpr.int64 (-2))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 39 (by decide) (by rfl)

theorem slice_fetch_43 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+43) = some
      { size := 2, kind := Kind.branch (some .nz) (base+64) } := by
  apply fetchWith_of_loaded_at decodeE hc 43 (by decide)
  change some (⟨2, .branch (some .nz) ((base+43)+2+19)⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem slice_fetch_45 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+45) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rdi Width.W64))
                      (Operand.regOrMem
                        (RegOrMem.mem
                          { base := some (RegOrRip.reg Reg64.rdi), idx := none, disp := ConstExpr.int64 16 })))) } := by
  exact fetchWith_of_loaded_at decodeE hc 45 (by decide) (by rfl)

theorem slice_fetch_49 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+49) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rdx Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rcx Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 49 (by decide) (by rfl)

theorem slice_fetch_52 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceEntryBytes) :
    fetchE mem (base+52) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rsi Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rax Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 52 (by decide) (by rfl)

theorem model_fetch_0 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec modelEntryBytes) :
    fetchE mem (base+0) = some
      { size := 4, kind := Kind.endbr64 } := by
  exact fetchWith_of_loaded_at decodeE hc 0 (by decide) (by rfl)

theorem model_fetch_4 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec modelEntryBytes) :
    fetchE mem (base+4) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W8
                    (Operation.cmp
                      (RegOrMem.mem { base := some (RegOrRip.reg Reg64.rdi), idx := none, disp := ConstExpr.int64 7 })
                      (Operand.imm (ConstExpr.int64 (-2))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 4 (by decide) (by rfl)

theorem model_fetch_8 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec modelEntryBytes) :
    fetchE mem (base+8) = some
      { size := 2, kind := Kind.branch (some .nz) (base+32) } := by
  apply fetchWith_of_loaded_at decodeE hc 8 (by decide)
  change some (⟨2, .branch (some .nz) ((base+8)+2+22)⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem model_fetch_10 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec modelEntryBytes) :
    fetchE mem (base+10) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rdi Width.W64))
                      (Operand.regOrMem
                        (RegOrMem.mem
                          { base := some (RegOrRip.reg Reg64.rdi), idx := none, disp := ConstExpr.int64 16 })))) } := by
  exact fetchWith_of_loaded_at decodeE hc 10 (by decide) (by rfl)

theorem model_fetch_14 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec modelEntryBytes) :
    fetchE mem (base+14) = some
      { size := 2,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W32
                    (Operation.xor
                      (RegOrMem.reg (Reg.low Reg64.rsi Width.W32))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rsi Width.W32))))) } := by
  exact fetchWith_of_loaded_at decodeE hc 14 (by decide) (by rfl)

theorem model_fetch_16 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec modelEntryBytes) :
    fetchE mem (base+16) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rdx Width.W64))
                      (Operand.regOrMem
                        (RegOrMem.mem
                          { base := some (RegOrRip.reg Reg64.rdi), idx := none, disp := ConstExpr.int64 8 })))) } := by
  exact fetchWith_of_loaded_at decodeE hc 16 (by decide) (by rfl)

end Mochi.Machine.Mmap
