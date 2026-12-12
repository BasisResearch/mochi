import MochiMmap.SliceBodyCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_body_fetch_0 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+0) = some
      { size := 2,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.r13 Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide) (by rfl)

theorem slice_body_fetch_2 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+2) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.r13 Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rdi Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 2 (by decide) (by rfl)

theorem slice_body_fetch_5 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+5) = some
      { size := 2,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.r12 Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 5 (by decide) (by rfl)

theorem slice_body_fetch_7 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+7) = some
      { size := 1,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rbp Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 7 (by decide) (by rfl)

theorem slice_body_fetch_8 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+8) = some
      { size := 1,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rbx Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 8 (by decide) (by rfl)

theorem slice_body_fetch_9 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+9) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.sub (RegOrMem.reg (Reg.low Reg64.rsp Width.W64)) (Operand.imm (ConstExpr.int64 24)))) } := by
  exact fetchWith_of_loaded_at decodeF hc 9 (by decide) (by rfl)

theorem slice_body_fetch_13 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+13) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rbp Width.W64))
                      (Operand.regOrMem
                        (RegOrMem.mem
                          { base := some (RegOrRip.reg Reg64.rdi), idx := none, disp := ConstExpr.int64 8 })))) } := by
  exact fetchWith_of_loaded_at decodeF hc 13 (by decide) (by rfl)

theorem slice_body_fetch_17 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+17) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.cmp
                      (RegOrMem.reg (Reg.low Reg64.rsi Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rbp Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 17 (by decide) (by rfl)

theorem slice_body_fetch_20 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+20) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.cmovcc
                      (CondCode.a)
                      (Reg.low Reg64.rsi Width.W64)
                      (RegOrMem.reg (Reg.low Reg64.rbp Width.W64)))) } := by
  exact fetchWith_of_loaded_at decodeF hc 20 (by decide) (by rfl)

theorem slice_body_fetch_24 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+24) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.sub
                      (RegOrMem.reg (Reg.low Reg64.rbp Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rsi Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 24 (by decide) (by rfl)

theorem slice_body_fetch_27 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+27) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.cmp
                      (RegOrMem.reg (Reg.low Reg64.rbp Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rdx Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 27 (by decide) (by rfl)

theorem slice_body_fetch_30 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+30) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.cmovcc
                      (CondCode.a)
                      (Reg.low Reg64.rbp Width.W64)
                      (RegOrMem.reg (Reg.low Reg64.rdx Width.W64)))) } := by
  exact fetchWith_of_loaded_at decodeF hc 30 (by decide) (by rfl)

theorem slice_body_fetch_34 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+34) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.rdi Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rbp Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 34 (by decide) (by rfl)

theorem slice_body_fetch_37 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+37) = some
      { size := 4,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.add (RegOrMem.reg (Reg.low Reg64.rdi Width.W64)) (Operand.imm (ConstExpr.int64 24)))) } := by
  exact fetchWith_of_loaded_at decodeF hc 37 (by decide) (by rfl)

theorem slice_body_fetch_41 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+41) = some
      { size := 6, kind := Kind.branch (some .c) (base+232) } := by
  apply fetchWith_of_loaded_at decodeF hc 41 (by decide)
  change some (⟨6,.branch (some .c) ((base+41)+6+185)⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem slice_body_fetch_47 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+47) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W64
                    (Operation.mov
                      (RegOrMem.reg (Reg.low Reg64.r12 Width.W64))
                      (Operand.regOrMem (RegOrMem.reg (Reg.low Reg64.rsi Width.W64))))) } := by
  exact fetchWith_of_loaded_at decodeF hc 47 (by decide) (by rfl)

theorem slice_body_fetch_50 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec sliceBodyPrefixBytes) :
    fetchF mem (base+50) = some
      { size := 3,
        kind := Kind.instruction
                  (Instr.regular
                    Width.W64
                    Width.W8
                    (Operation.setcc (CondCode.c) (RegOrMem.reg (Reg.low Reg64.rbx Width.W8)))) } := by
  exact fetchWith_of_loaded_at decodeF hc 50 (by decide) (by rfl)

end Mochi.Machine.Mmap
