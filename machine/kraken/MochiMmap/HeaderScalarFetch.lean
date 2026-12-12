import MochiMmap.HeaderScalarCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem header_count_fetch {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+63).toBitVec headerCountBytes) :
    fetchF mem (base+63) = some ⟨6,.instruction (.regular .W64 .W32 (.mov (.mem ⟨some (.reg .rax),none,.int64 0⟩) (.imm (.int64 1))))⟩ := by
  simpa only [fetchF,show (.ofNat 0 : Int64) = 0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨6,.instruction (.regular .W64 .W32 (.mov (.mem ⟨some (.reg .rax),none,.int64 0⟩) (.imm (.int64 1))))⟩) (by rfl)

theorem header_pointer_fetch {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+69).toBitVec headerPointerBytes) :
    fetchF mem (base+69) = some ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))⟩ := by
  simpa only [fetchF,show (.ofNat 0 : Int64) = 0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))⟩) (by rfl)

theorem header_tag_value_fetch {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+76).toBitVec headerTagValueBytes) :
    fetchF mem (base+76) = some ⟨5,.instruction (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 4294965249))))⟩ := by
  simpa only [fetchF,show (.ofNat 0 : Int64) = 0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨5,.instruction (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 4294965249))))⟩) (by rfl)

theorem header_tag_store_fetch {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+81).toBitVec headerTagStoreBytes) :
    fetchF mem (base+81) = some ⟨4,.instruction (.regular .W64 .W16 (.mov (.mem ⟨some (.reg .rcx),none,.int64 6⟩) (.regOrMem (.reg (.low .rax .W16)))))⟩ := by
  simpa only [fetchF,show (.ofNat 0 : Int64) = 0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨4,.instruction (.regular .W64 .W16 (.mov (.mem ⟨some (.reg .rcx),none,.int64 6⟩) (.regOrMem (.reg (.low .rax .W16)))))⟩) (by rfl)

end Mochi.Machine.Mmap
