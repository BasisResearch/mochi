module

public import MochiMmap.Bytes
import all Kraken.X64.Semantics
import all Kraken.Mem

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding

abbrev reg (r : Reg64) (w : Width) : RegOrMem w := .reg (.low r w)
abbrev operand (r : Reg64) (w : Width) : Operand w := .reg (.low r w)
abbrev immediate (i : Int64) : Operand w := .imm (.int64 i)
abbrev memory (base : Reg64) (disp : Int64) : AddrExpr :=
  ⟨some (.reg base), none, .int64 disp⟩
abbrev indexed (base index : Reg64) (disp : Int64) : AddrExpr :=
  ⟨some (.reg base), some ⟨index, .W8⟩, .int64 disp⟩
abbrev regular (w : Width) (i : Operation w) : Kind := .instruction (.regular .W64 w i)

theorem u8_fetch_0 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 0 = some ⟨4, .endbr64⟩ :=
  fetch_of_loaded hc 0 (by decide) (by decide)

theorem u8_fetch_4 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 4 = some ⟨4, regular .W64 (.sub (reg .rsp .W64) (immediate 24))⟩ :=
  fetch_of_loaded hc 4 (by decide) (by decide)

theorem u8_fetch_8 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 8 = some ⟨3, regular .W64 (.mov (reg .rcx .W64) (operand .rdi .W64))⟩ :=
  fetch_of_loaded hc 8 (by decide) (by decide)

theorem u8_fetch_11 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 11 = some ⟨3, regular .W64 (.mov (reg .rax .W64) (operand .rsi .W64))⟩ :=
  fetch_of_loaded hc 11 (by decide) (by decide)

theorem u8_fetch_14 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 14 = some ⟨4, regular .W8 (.cmp (.mem (memory .rdi 7)) (immediate (-2)))⟩ :=
  fetch_of_loaded hc 14 (by decide) (by decide)

theorem u8_fetch_18 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 18 = some ⟨2, .branch (some .nz) 80⟩ :=
  fetch_of_loaded hc 18 (by decide) (by decide)

theorem u8_fetch_20 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 20 = some ⟨2, regular .W32 (.mov (reg .rdx .W32) (operand .rax .W32))⟩ :=
  fetch_of_loaded hc 20 (by decide) (by decide)

theorem u8_fetch_22 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 22 = some ⟨3, regular .W32 (.and (reg .rdx .W32) (immediate 1))⟩ :=
  fetch_of_loaded hc 22 (by decide) (by decide)

theorem u8_fetch_25 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 25 = some ⟨2, .branch (some .z) 53⟩ :=
  fetch_of_loaded hc 25 (by decide) (by decide)

theorem u8_fetch_27 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 27 = some ⟨4, regular .W64 (.mov (reg .rcx .W64) (.mem (memory .rcx 16)))⟩ :=
  fetch_of_loaded hc 27 (by decide) (by decide)

theorem u8_fetch_31 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 31 = some ⟨3, regular .W64 (.shr (reg .rax .W64) (.imm8 (.int64 1)))⟩ :=
  fetch_of_loaded hc 31 (by decide) (by decide)

theorem u8_fetch_34 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 34 = some ⟨2, regular .W32 (.xor (reg .rdx .W32) (operand .rdx .W32))⟩ :=
  fetch_of_loaded hc 34 (by decide) (by decide)

theorem u8_fetch_36 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 36 = some ⟨4, regular .W64 (.cmp (reg .rax .W64) (.mem (memory .rcx 8)))⟩ :=
  fetch_of_loaded hc 36 (by decide) (by decide)

theorem u8_fetch_40 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 40 = some ⟨2, .branch (some .nc) 53⟩ :=
  fetch_of_loaded hc 40 (by decide) (by decide)

theorem u8_fetch_42 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 42 = some ⟨4, regular .W64 (.cmp (reg .rax .W64) (immediate 15))⟩ :=
  fetch_of_loaded hc 42 (by decide) (by decide)

theorem u8_fetch_46 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 46 = some ⟨2, .branch (some .a) 64⟩ :=
  fetch_of_loaded hc 46 (by decide) (by decide)

theorem u8_fetch_48 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 48 = some ⟨5, regular .W32 (.movzx (w' := .W8) (reg .rdx .W32) (.mem (indexed .rcx .rax 16)))⟩ :=
  fetch_of_loaded hc 48 (by decide) (by decide)

theorem u8_fetch_53 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 53 = some ⟨2, regular .W32 (.mov (reg .rax .W32) (operand .rdx .W32))⟩ :=
  fetch_of_loaded hc 53 (by decide) (by decide)

theorem u8_fetch_55 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 55 = some ⟨4, regular .W64 (.add (reg .rsp .W64) (immediate 24))⟩ :=
  fetch_of_loaded hc 55 (by decide) (by decide)

theorem u8_fetch_59 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 59 = some ⟨1, regular .W64 .ret⟩ :=
  fetch_of_loaded hc 59 (by decide) (by decide)

theorem u8_fetch_64 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 64 = some ⟨3, regular .W64 (.mov (reg .rdx .W64) (.mem (memory .rcx 0)))⟩ :=
  fetch_of_loaded hc 64 (by decide) (by decide)

theorem u8_fetch_67 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 67 = some ⟨4, regular .W32 (.movzx (w' := .W8) (reg .rdx .W32) (.mem (indexed .rdx .rax 0)))⟩ :=
  fetch_of_loaded hc 67 (by decide) (by decide)

theorem u8_fetch_71 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 71 = some ⟨4, regular .W64 (.add (reg .rsp .W64) (immediate 24))⟩ :=
  fetch_of_loaded hc 71 (by decide) (by decide)

theorem u8_fetch_75 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 75 = some ⟨2, regular .W32 (.mov (reg .rax .W32) (operand .rdx .W32))⟩ :=
  fetch_of_loaded hc 75 (by decide) (by decide)

theorem u8_fetch_77 {m : DataMem} (hc : BytesAt m 0 u8Bytes) :
    fetch m 77 = some ⟨1, regular .W64 .ret⟩ :=
  fetch_of_loaded hc 77 (by decide) (by decide)

theorem u8_fetch_0_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m base = some ⟨4, .endbr64⟩ := by
  simpa using (fetch_of_loaded_at hc 0 (by decide) (by rfl))

theorem u8_fetch_4_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 4) = some ⟨4, regular .W64 (.sub (reg .rsp .W64) (immediate 24))⟩ := by
  exact fetch_of_loaded_at hc 4 (by decide) (by rfl)

theorem u8_fetch_8_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 8) = some ⟨3, regular .W64 (.mov (reg .rcx .W64) (operand .rdi .W64))⟩ := by
  exact fetch_of_loaded_at hc 8 (by decide) (by rfl)

theorem u8_fetch_11_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 11) = some ⟨3, regular .W64 (.mov (reg .rax .W64) (operand .rsi .W64))⟩ := by
  exact fetch_of_loaded_at hc 11 (by decide) (by rfl)

theorem u8_fetch_14_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 14) = some ⟨4, regular .W8 (.cmp (.mem (memory .rdi 7)) (immediate (-2)))⟩ := by
  exact fetch_of_loaded_at hc 14 (by decide) (by rfl)

theorem u8_fetch_18_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 18) = some ⟨2, .branch (some .nz) (base + 80)⟩ := by
  apply fetch_of_loaded_at hc 18 (by decide)
  change some (⟨2, Kind.branch (some .nz) ((base + 18) + 2 + 60)⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem u8_fetch_20_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 20) = some ⟨2, regular .W32 (.mov (reg .rdx .W32) (operand .rax .W32))⟩ := by
  exact fetch_of_loaded_at hc 20 (by decide) (by rfl)

theorem u8_fetch_22_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 22) = some ⟨3, regular .W32 (.and (reg .rdx .W32) (immediate 1))⟩ := by
  exact fetch_of_loaded_at hc 22 (by decide) (by rfl)

theorem u8_fetch_25_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 25) = some ⟨2, .branch (some .z) (base + 53)⟩ := by
  apply fetch_of_loaded_at hc 25 (by decide)
  change some (⟨2, Kind.branch (some .z) ((base + 25) + 2 + 26)⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem u8_fetch_27_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 27) = some ⟨4, regular .W64 (.mov (reg .rcx .W64) (.mem (memory .rcx 16)))⟩ := by
  exact fetch_of_loaded_at hc 27 (by decide) (by rfl)

theorem u8_fetch_31_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 31) = some ⟨3, regular .W64 (.shr (reg .rax .W64) (.imm8 (.int64 1)))⟩ := by
  exact fetch_of_loaded_at hc 31 (by decide) (by rfl)

theorem u8_fetch_34_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 34) = some ⟨2, regular .W32 (.xor (reg .rdx .W32) (operand .rdx .W32))⟩ := by
  exact fetch_of_loaded_at hc 34 (by decide) (by rfl)

theorem u8_fetch_36_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 36) = some ⟨4, regular .W64 (.cmp (reg .rax .W64) (.mem (memory .rcx 8)))⟩ := by
  exact fetch_of_loaded_at hc 36 (by decide) (by rfl)

theorem u8_fetch_40_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 40) = some ⟨2, .branch (some .nc) (base + 53)⟩ := by
  apply fetch_of_loaded_at hc 40 (by decide)
  change some (⟨2, Kind.branch (some .nc) ((base + 40) + 2 + 11)⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem u8_fetch_42_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 42) = some ⟨4, regular .W64 (.cmp (reg .rax .W64) (immediate 15))⟩ := by
  exact fetch_of_loaded_at hc 42 (by decide) (by rfl)

theorem u8_fetch_46_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 46) = some ⟨2, .branch (some .a) (base + 64)⟩ := by
  apply fetch_of_loaded_at hc 46 (by decide)
  change some (⟨2, Kind.branch (some .a) ((base + 46) + 2 + 16)⟩ : Decoded) = _
  simp [Int64.add_assoc]

theorem u8_fetch_48_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 48) = some ⟨5, regular .W32 (.movzx (w' := .W8) (reg .rdx .W32) (.mem (indexed .rcx .rax 16)))⟩ := by
  exact fetch_of_loaded_at hc 48 (by decide) (by rfl)

theorem u8_fetch_53_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 53) = some ⟨2, regular .W32 (.mov (reg .rax .W32) (operand .rdx .W32))⟩ := by
  exact fetch_of_loaded_at hc 53 (by decide) (by rfl)

theorem u8_fetch_55_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 55) = some ⟨4, regular .W64 (.add (reg .rsp .W64) (immediate 24))⟩ := by
  exact fetch_of_loaded_at hc 55 (by decide) (by rfl)

theorem u8_fetch_59_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 59) = some ⟨1, regular .W64 .ret⟩ := by
  exact fetch_of_loaded_at hc 59 (by decide) (by rfl)

theorem u8_fetch_64_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 64) = some ⟨3, regular .W64 (.mov (reg .rdx .W64) (.mem (memory .rcx 0)))⟩ := by
  exact fetch_of_loaded_at hc 64 (by decide) (by rfl)

theorem u8_fetch_67_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 67) = some ⟨4, regular .W32 (.movzx (w' := .W8) (reg .rdx .W32) (.mem (indexed .rdx .rax 0)))⟩ := by
  exact fetch_of_loaded_at hc 67 (by decide) (by rfl)

theorem u8_fetch_71_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 71) = some ⟨4, regular .W64 (.add (reg .rsp .W64) (immediate 24))⟩ := by
  exact fetch_of_loaded_at hc 71 (by decide) (by rfl)

theorem u8_fetch_75_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 75) = some ⟨2, regular .W32 (.mov (reg .rax .W32) (operand .rdx .W32))⟩ := by
  exact fetch_of_loaded_at hc 75 (by decide) (by rfl)

theorem u8_fetch_77_at {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u8Bytes) :
    fetch m (base + 77) = some ⟨1, regular .W64 .ret⟩ := by
  exact fetch_of_loaded_at hc 77 (by decide) (by rfl)

end Mochi.Machine.Mmap
