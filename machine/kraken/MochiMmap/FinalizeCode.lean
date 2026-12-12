import MochiMmap.FinalizeBytes
import MochiMmap.DecodeF

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem finalize_prefix_decodes :
    (Encoding.scanF finalizePrefixBytes.length 0 finalizePrefixBytes).isSome = true := by decide

theorem finalize_prepare_decodes :
    (Encoding.scanF finalizePrepareBytes.length 0 finalizePrepareBytes).isSome = true := by decide

theorem finalize_reload_decodes :
    (Encoding.scanF finalizeReloadBytes.length 0 finalizeReloadBytes).isSome = true := by decide

theorem finalize_fetch_0 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec finalizePrefixBytes) :
    fetchF mem (base+0) = some ⟨4,.endbr64⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨4,.endbr64⟩) (by rfl)

theorem finalize_fetch_4 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec finalizePrefixBytes) :
    fetchF mem (base+4) = some ⟨4,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem ⟨some (.reg .rdi),none,.int64 8⟩))))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 4 (by decide) (d := ⟨4,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem ⟨some (.reg .rdi),none,.int64 8⟩))))⟩) (by rfl)

theorem finalize_fetch_8 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec finalizePrefixBytes) :
    fetchF mem (base+8) = some ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rdi .W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 8 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rdi .W64)))))⟩) (by rfl)

theorem finalize_fetch_11 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec finalizePrefixBytes) :
    fetchF mem (base+11) = some ⟨3,.instruction (.regular .W64 .W64 (.test (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rsi .W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeF hc 11 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.test (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rsi .W64)))))⟩) (by rfl)

theorem finalize_fetch_24 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+24).toBitVec finalizePrepareBytes) :
    fetchF mem (base+24) = some ⟨4,.instruction (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 24))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (24+.ofNat 0 : Int64)=24 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨4,.instruction (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 24))))⟩) (by rfl)

theorem finalize_fetch_28 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+24).toBitVec finalizePrepareBytes) :
    fetchF mem (base+28) = some ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem ⟨some (.reg .rdi),none,.int64 0⟩))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (24+.ofNat 4 : Int64)=28 by decide] using
    fetchWith_of_loaded_at decodeF hc 4 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem ⟨some (.reg .rdi),none,.int64 0⟩))))⟩) (by rfl)

theorem finalize_fetch_31 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+24).toBitVec finalizePrepareBytes) :
    fetchF mem (base+31) = some ⟨5,.instruction (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp),none,.int64 8⟩) (.regOrMem (.reg (.low .rdx .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (24+.ofNat 7 : Int64)=31 by decide] using
    fetchWith_of_loaded_at decodeF hc 7 (by decide) (d := ⟨5,.instruction (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp),none,.int64 8⟩) (.regOrMem (.reg (.low .rdx .W64)))))⟩) (by rfl)

theorem finalize_fetch_41 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+41).toBitVec finalizeReloadBytes) :
    fetchF mem (base+41) = some ⟨5,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem ⟨some (.reg .rsp),none,.int64 8⟩))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (41+.ofNat 0 : Int64)=41 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨5,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem ⟨some (.reg .rsp),none,.int64 8⟩))))⟩) (by rfl)

theorem finalize_fetch_46 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+41).toBitVec finalizeReloadBytes) :
    fetchF mem (base+46) = some ⟨4,.instruction (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 24))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (41+.ofNat 5 : Int64)=46 by decide] using
    fetchWith_of_loaded_at decodeF hc 5 (by decide) (d := ⟨4,.instruction (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 24))))⟩) (by rfl)

theorem finalize_fetch_14 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec finalizePrefixBytes) :
    fetchF mem (base+14) = some ⟨2,.branch (some .nz) (base+24)⟩ := by
  have h := fetchWith_of_loaded_at decodeF hc 14 (by decide)
    (d := ⟨2,.branch (some .nz) ((base+.ofNat 14)+2+8)⟩) (by rfl)
  simpa only [fetchF,Int64.add_assoc,show (.ofNat 14 : Int64)=14 by rfl,
    show (14+(2+8) : Int64)=24 by decide] using h

end Mochi.Machine.Mmap
