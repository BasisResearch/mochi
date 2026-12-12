import MochiMmap.SlicePayloadCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_payload_fetch_176 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+176).toBitVec slicePayloadPrefixBytes) :
    fetchF mem (base+176) = some ⟨3,.instruction (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (176+.ofNat 0 : Int64)=176 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩) (by rfl)

theorem slice_payload_fetch_181 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+176).toBitVec slicePayloadPrefixBytes) :
    fetchF mem (base+181) = some ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (176+.ofNat 5 : Int64)=181 by decide] using
    fetchWith_of_loaded_at decodeF hc 5 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩) (by rfl)

theorem slice_payload_fetch_184 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+176).toBitVec slicePayloadPrefixBytes) :
    fetchF mem (base+184) = some ⟨5,.instruction (.regular .W64 .W64 (.lea .rdi ⟨some (.reg .rcx),some ⟨.rbx,.W8⟩,.int64 24⟩))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (176+.ofNat 8 : Int64)=184 by decide] using
    fetchWith_of_loaded_at decodeF hc 8 (by decide) (d := ⟨5,.instruction (.regular .W64 .W64 (.lea .rdi ⟨some (.reg .rcx),some ⟨.rbx,.W8⟩,.int64 24⟩))⟩) (by rfl)

theorem slice_payload_fetch_189 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+176).toBitVec slicePayloadPrefixBytes) :
    fetchF mem (base+189) = some ⟨4,.instruction (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.mem ⟨some (.reg .r13),none,.int64 0⟩))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (176+.ofNat 13 : Int64)=189 by decide] using
    fetchWith_of_loaded_at decodeF hc 13 (by decide) (d := ⟨4,.instruction (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.mem ⟨some (.reg .r13),none,.int64 0⟩))))⟩) (by rfl)

theorem slice_payload_fetch_193 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+176).toBitVec slicePayloadPrefixBytes) :
    fetchF mem (base+193) = some ⟨5,.instruction (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp),none,.int64 8⟩) (.regOrMem (.reg (.low .rcx .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (176+.ofNat 17 : Int64)=193 by decide] using
    fetchWith_of_loaded_at decodeF hc 17 (by decide) (d := ⟨5,.instruction (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rsp),none,.int64 8⟩) (.regOrMem (.reg (.low .rcx .W64)))))⟩) (by rfl)

theorem slice_payload_fetch_198 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+176).toBitVec slicePayloadPrefixBytes) :
    fetchF mem (base+198) = some ⟨3,.instruction (.regular .W64 .W64 (.sub (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (176+.ofNat 22 : Int64)=198 by decide] using
    fetchWith_of_loaded_at decodeF hc 22 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.sub (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))⟩) (by rfl)

theorem slice_payload_fetch_206 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+206).toBitVec slicePayloadReloadBytes) :
    fetchF mem (base+206) = some ⟨5,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem ⟨some (.reg .rsp),none,.int64 8⟩))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (206+.ofNat 0 : Int64)=206 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨5,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem ⟨some (.reg .rsp),none,.int64 8⟩))))⟩) (by rfl)

theorem slice_payload_fetch_179 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+176).toBitVec slicePayloadPrefixBytes) :
    fetchF mem (base+179) = some ⟨2,.branch (some .ae) (base+156)⟩ := by
  have h := fetchWith_of_loaded_at decodeF hc 3 (by decide)
    (d := ⟨2,.branch (some .ae) (((base+176)+.ofNat 3)+2+(-25))⟩) (by rfl)
  simpa only [fetchF,Int64.add_assoc,show (176+.ofNat 3 : Int64)=179 by decide,
    show (179+(2+(-25)) : Int64)=156 by decide] using h

end Mochi.Machine.Mmap
