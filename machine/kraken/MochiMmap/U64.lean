module

public import MochiMmap.U64Code
public import MochiMmap.Execute
public import MochiMmap.U64Executor
public import MochiMmap.U8At

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem u64_fetch_0 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m base = some ⟨4, .endbr64⟩ := by
  simpa [fetchC] using (fetchWith_of_loaded_at decodeC hc 0 (by decide) (by rfl))
theorem u64_fetch_4 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 4) = some ⟨3, regular .W64 (.mov (reg .rcx .W64) (operand .rsi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 4 (by decide) (by rfl)
theorem u64_fetch_7 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 7) = some ⟨4, regular .W8 (.cmp (.mem (memory .rdi 7)) (immediate (-2)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 7 (by decide) (by rfl)
theorem u64_fetch_11 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 11) = some ⟨6, .branch (some .nz) (base + 144)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 11 (by decide)
  change some (⟨6, Kind.branch (some .nz) ((base + 11) + 6 + (127))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_17 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 17) = some ⟨4, regular .W8 (.test (reg .rsi .W8) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 17 (by decide) (by rfl)
theorem u64_fetch_21 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 21) = some ⟨2, .branch (some .z) (base + 128)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 21 (by decide)
  change some (⟨2, Kind.branch (some .z) ((base + 21) + 2 + (105))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_23 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 23) = some ⟨4, regular .W64 (.mov (reg .rsi .W64) (.mem (memory .rdi 16)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 23 (by decide) (by rfl)
theorem u64_fetch_27 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 27) = some ⟨4, regular .W64 (.mov (reg .rax .W64) (.mem (memory .rsi 8)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 27 (by decide) (by rfl)
theorem u64_fetch_31 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 31) = some ⟨4, regular .W64 (.cmp (reg .rax .W64) (immediate 7))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 31 (by decide) (by rfl)
theorem u64_fetch_35 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 35) = some ⟨2, .branch (some .be) (base + 128)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 35 (by decide)
  change some (⟨2, Kind.branch (some .be) ((base + 35) + 2 + (91))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_37 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 37) = some ⟨3, regular .W64 (.shr (reg .rcx .W64) (.imm8 (.int64 1)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 37 (by decide) (by rfl)
theorem u64_fetch_40 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 40) = some ⟨4, regular .W64 (.sub (reg .rax .W64) (immediate 8))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 40 (by decide) (by rfl)
theorem u64_fetch_44 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 44) = some ⟨3, regular .W64 (.cmp (reg .rax .W64) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 44 (by decide) (by rfl)
theorem u64_fetch_47 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 47) = some ⟨2, .branch (some .c) (base + 128)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 47 (by decide)
  change some (⟨2, Kind.branch (some .c) ((base + 47) + 2 + (79))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_49 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 49) = some ⟨4, regular .W64 (.lea (.low .rax .W64) (memory .rcx 7))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 49 (by decide) (by rfl)
theorem u64_fetch_53 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 53) = some ⟨2, regular .W32 (.xor (reg .rdi .W32) (operand .rdi .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 53 (by decide) (by rfl)
theorem u64_fetch_55 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 55) = some ⟨2, .branch none (base + 81)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 55 (by decide)
  change some (⟨2, Kind.branch none ((base + 55) + 2 + (24))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_57 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 57) = some ⟨7, regular .W32 (.nop 7)⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 57 (by decide) (by rfl)
theorem u64_fetch_64 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 64) = some ⟨5, regular .W32 (.movzx (w' := .W8) (reg .rdx .W32) (.mem (indexed .rsi .rax 16)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 64 (by decide) (by rfl)
theorem u64_fetch_69 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 69) = some ⟨3, regular .W64 (.or (reg .rdi .W64) (operand .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 69 (by decide) (by rfl)
theorem u64_fetch_72 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 72) = some ⟨3, regular .W64 (.cmp (reg .rcx .W64) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 72 (by decide) (by rfl)
theorem u64_fetch_75 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 75) = some ⟨2, .branch (some .z) (base + 106)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 75 (by decide)
  change some (⟨2, Kind.branch (some .z) ((base + 75) + 2 + (29))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_77 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 77) = some ⟨4, regular .W64 (.sub (reg .rax .W64) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 77 (by decide) (by rfl)
theorem u64_fetch_81 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 81) = some ⟨4, regular .W64 (.shl (reg .rdi .W64) (.imm8 (.int64 8)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 81 (by decide) (by rfl)
theorem u64_fetch_85 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 85) = some ⟨4, regular .W64 (.cmp (reg .rax .W64) (immediate 15))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 85 (by decide) (by rfl)
theorem u64_fetch_89 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 89) = some ⟨2, .branch (some .be) (base + 64)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 89 (by decide)
  change some (⟨2, Kind.branch (some .be) ((base + 89) + 2 + (-27))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_91 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 91) = some ⟨3, regular .W64 (.mov (reg .rdx .W64) (.mem (memory .rsi 0)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 91 (by decide) (by rfl)
theorem u64_fetch_94 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 94) = some ⟨4, regular .W32 (.movzx (w' := .W8) (reg .rdx .W32) (.mem (indexed .rdx .rax 0)))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 94 (by decide) (by rfl)
theorem u64_fetch_98 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 98) = some ⟨3, regular .W64 (.or (reg .rdi .W64) (operand .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 98 (by decide) (by rfl)
theorem u64_fetch_101 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 101) = some ⟨3, regular .W64 (.cmp (reg .rcx .W64) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 101 (by decide) (by rfl)
theorem u64_fetch_104 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 104) = some ⟨2, .branch (some .nz) (base + 77)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 104 (by decide)
  change some (⟨2, Kind.branch (some .nz) ((base + 104) + 2 + (-29))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_106 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 106) = some ⟨3, regular .W64 (.test (reg .rdi .W64) (operand .rdi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 106 (by decide) (by rfl)
theorem u64_fetch_109 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 109) = some ⟨6, .branch (some .s) (base + 324)⟩ := by
  apply fetchWith_of_loaded_at decodeC hc 109 (by decide)
  change some (⟨6, Kind.branch (some .s) ((base + 109) + 6 + (209))⟩ : Decoded) = _
  simp [Int64.add_assoc]
theorem u64_fetch_115 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 115) = some ⟨5, regular .W64 (.lea (.low .rax .W64) (indexed .rdi .rdi 1))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 115 (by decide) (by rfl)
theorem u64_fetch_120 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 120) = some ⟨1, regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 120 (by decide) (by rfl)
theorem u64_fetch_121 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 121) = some ⟨7, regular .W32 (.nop 7)⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 121 (by decide) (by rfl)
theorem u64_fetch_128 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 128) = some ⟨5, regular .W32 (.mov (reg .rax .W32) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 128 (by decide) (by rfl)
theorem u64_fetch_133 {m : DataMem} (base : Int64) (hc : BytesAt m base.toBitVec u64Bytes) :
    fetchC m (base + 133) = some ⟨1, regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeC hc 133 (by decide) (by rfl)

/-- The non-scalar offset path returns the runtime's scalar zero without
reading a map size or payload. -/
theorem u64_even_returns_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7#64) 1 = some 254)
    (heven : (d.regs.rsi.toBitVec.take 8 &&& 1#8) = 0#8)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith execute stop (U8Result d 1) 16 ⟨d, base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have h4 := hs 4 (by decide)
  have h7 := hs 7 (by decide)
  have h11 := hs 11 (by decide)
  have h17 := hs 17 (by decide)
  have h21 := hs 21 (by decide)
  have h128 := hs 128 (by decide)
  have h133 := hs 133 (by decide)
  refine runsWith_step (hexec.start d) h0 (u64_fetch_0 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 4 (by decide)) h4 (u64_fetch_4 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 7 (by decide)) h7 (u64_fetch_7 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hexec.code _ 11 (by decide)) h11 (u64_fetch_11 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 17 (by decide)) h17 (u64_fetch_17 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, Reg64s.get_low_W8, heven, Effects.All, StatusFlags.from_result]
  intro af
  refine runsWith_step (hexec.code _ 21 (by decide)) h21 (u64_fetch_21 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 128 (by decide)) h128 (u64_fetch_128 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 133 (by decide)) h133 (u64_fetch_133 base hc) ?_
  simp_mmap_at
  simp [hret, Effects.All, runsWith, U8Result, BitVec.take]

theorem u64_even_returns (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7#64) 1 = some 254)
    (heven : (d.regs.rsi.toBitVec.take 8 &&& 1#8) = 0#8)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchC stop (U8Result d 1) 16 ⟨d, base⟩ := by
  simpa only [runsWith_base] using
    u64_even_returns_exec (stepWith fetchC) d base stop (U64Executor.base base) hc hs htag heven hret

end Mochi.Machine.Mmap
