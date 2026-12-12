import MochiMmap.Rel32

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The initialization entry and stack reservation before its relocated LEAs. -/
def initPrefixBytes : List UInt8 := [0xf3,0x0f,0x1e,0xfa,0x48,0x83,0xec,0x08]

/-- The stack restoration and return after storing the registered class. -/
def initReturnBytes : List UInt8 := [0x48,0x83,0xc4,0x08,0xc3]

theorem init_prefix_decodes :
    (scanF initPrefixBytes.length 0 initPrefixBytes).isSome = true := by decide

theorem init_return_decodes :
    (scanF initReturnBytes.length 0 initReturnBytes).isSome = true := by decide

theorem init_fetch_0 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec initPrefixBytes) :
    fetchF mem (base+0) = some ⟨4,.endbr64⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨4,.endbr64⟩) (by rfl)

theorem init_fetch_4 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec initPrefixBytes) :
    fetchF mem (base+4) = some ⟨4,regular .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 8)))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 4 (by decide)
    (d := ⟨4,regular .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 8)))⟩) (by rfl)

/-- These callback displacements agree in the self-built shim and installed client. -/
def initForeachBytes : List UInt8 := [0x48,0x8d,0x35,0xe1,0xff,0xff,0xff]
def initFinalizerBytes : List UInt8 := [0x48,0x8d,0x3d,0x1a,0x00,0x00,0x00]

/-- The global-slot displacement in the local shared shim and installed client. -/
def initClassLocalBytes : List UInt8 := [0x48,0x89,0x05,0xee,0x2c,0x00,0x00]
def initClassLegacyBytes : List UInt8 := [0x48,0x89,0x05,0x96,0x27,0x2a,0x00]

theorem init_foreach_fixed_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec initForeachBytes) :
    fetchF mem (pc+0) = some ⟨7,regular .W64 (.lea (.low .rsi .W64) ⟨some .rip,none,.int64 (-31)⟩)⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide)
    (d := ⟨7,regular .W64 (.lea (.low .rsi .W64) ⟨some .rip,none,.int64 (-31)⟩)⟩) (by rfl)

theorem init_finalizer_fixed_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec initFinalizerBytes) :
    fetchF mem (pc+0) = some ⟨7,regular .W64 (.lea (.low .rdi .W64) ⟨some .rip,none,.int64 26⟩)⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide)
    (d := ⟨7,regular .W64 (.lea (.low .rdi .W64) ⟨some .rip,none,.int64 26⟩)⟩) (by rfl)

theorem init_class_local_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec initClassLocalBytes) :
    fetchF mem (pc+0) = some ⟨7,regular .W64 (.mov (.mem ⟨some .rip,none,.int64 0x2cee⟩) (.regOrMem (.reg (.low .rax .W64))))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide)
    (d := ⟨7,regular .W64 (.mov (.mem ⟨some .rip,none,.int64 0x2cee⟩) (.regOrMem (.reg (.low .rax .W64))))⟩) (by rfl)

theorem init_class_legacy_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec initClassLegacyBytes) :
    fetchF mem (pc+0) = some ⟨7,regular .W64 (.mov (.mem ⟨some .rip,none,.int64 0x2a2796⟩) (.regOrMem (.reg (.low .rax .W64))))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide)
    (d := ⟨7,regular .W64 (.mov (.mem ⟨some .rip,none,.int64 0x2a2796⟩) (.regOrMem (.reg (.low .rax .W64))))⟩) (by rfl)

/-- The class-slot displacement in the next installed Linux client. -/
def initClassClientBytes : List UInt8 := [0x48,0x89,0x05,0xf6,0x3d,0x2a,0x00]

theorem init_class_client_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec initClassClientBytes) :
    fetchF mem (pc+0) = some ⟨7,regular .W64
      (.mov (.mem ⟨some .rip,none,.int64 0x2a3df6⟩) (.regOrMem (.reg (.low .rax .W64))))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide)
    (d := ⟨7,regular .W64
      (.mov (.mem ⟨some .rip,none,.int64 0x2a3df6⟩) (.regOrMem (.reg (.low .rax .W64))))⟩) (by rfl)

theorem init_return_fetch_0 {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec initReturnBytes) :
    fetchF mem (pc+0) = some ⟨4,regular .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8)))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide)
    (d := ⟨4,regular .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8)))⟩) (by rfl)

theorem init_return_fetch_4 {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec initReturnBytes) :
    fetchF mem (pc+4) = some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 4 (by decide)
    (d := ⟨1,regular .W64 .ret⟩) (by rfl)

end Mochi.Machine.Mmap
