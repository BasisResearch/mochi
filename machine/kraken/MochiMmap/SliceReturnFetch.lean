import MochiMmap.SliceReturnCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_short_return_fetch_156 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+156).toBitVec sliceShortReturnBytes) :
    fetchF mem (base+156) = some ⟨4,.instruction (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 24))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (156+.ofNat 0 : Int64) = 156 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (by rfl)

theorem slice_short_return_fetch_160 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+156).toBitVec sliceShortReturnBytes) :
    fetchF mem (base+160) = some ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (156+.ofNat 4 : Int64) = 160 by decide] using
    fetchWith_of_loaded_at decodeF hc 4 (by decide) (by rfl)

theorem slice_short_return_fetch_163 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+156).toBitVec sliceShortReturnBytes) :
    fetchF mem (base+163) = some ⟨1,.instruction (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (156+.ofNat 7 : Int64) = 163 by decide] using
    fetchWith_of_loaded_at decodeF hc 7 (by decide) (by rfl)

theorem slice_short_return_fetch_164 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+156).toBitVec sliceShortReturnBytes) :
    fetchF mem (base+164) = some ⟨1,.instruction (.regular .W64 .W64 (.pop (.reg (.low .rbp .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (156+.ofNat 8 : Int64) = 164 by decide] using
    fetchWith_of_loaded_at decodeF hc 8 (by decide) (by rfl)

theorem slice_short_return_fetch_165 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+156).toBitVec sliceShortReturnBytes) :
    fetchF mem (base+165) = some ⟨2,.instruction (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (156+.ofNat 9 : Int64) = 165 by decide] using
    fetchWith_of_loaded_at decodeF hc 9 (by decide) (by rfl)

theorem slice_short_return_fetch_167 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+156).toBitVec sliceShortReturnBytes) :
    fetchF mem (base+167) = some ⟨2,.instruction (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (156+.ofNat 11 : Int64) = 167 by decide] using
    fetchWith_of_loaded_at decodeF hc 11 (by decide) (by rfl)

theorem slice_short_return_fetch_169 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+156).toBitVec sliceShortReturnBytes) :
    fetchF mem (base+169) = some ⟨1,.instruction (.regular .W64 .W64 (.ret))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (156+.ofNat 13 : Int64) = 169 by decide] using
    fetchWith_of_loaded_at decodeF hc 13 (by decide) (by rfl)

theorem slice_payload_return_fetch_211 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+211).toBitVec slicePayloadReturnBytes) :
    fetchF mem (base+211) = some ⟨4,.instruction (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 24))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (211+.ofNat 0 : Int64) = 211 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (by rfl)

theorem slice_payload_return_fetch_215 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+211).toBitVec slicePayloadReturnBytes) :
    fetchF mem (base+215) = some ⟨1,.instruction (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (211+.ofNat 4 : Int64) = 215 by decide] using
    fetchWith_of_loaded_at decodeF hc 4 (by decide) (by rfl)

theorem slice_payload_return_fetch_216 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+211).toBitVec slicePayloadReturnBytes) :
    fetchF mem (base+216) = some ⟨1,.instruction (.regular .W64 .W64 (.pop (.reg (.low .rbp .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (211+.ofNat 5 : Int64) = 216 by decide] using
    fetchWith_of_loaded_at decodeF hc 5 (by decide) (by rfl)

theorem slice_payload_return_fetch_217 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+211).toBitVec slicePayloadReturnBytes) :
    fetchF mem (base+217) = some ⟨3,.instruction (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (211+.ofNat 6 : Int64) = 217 by decide] using
    fetchWith_of_loaded_at decodeF hc 6 (by decide) (by rfl)

theorem slice_payload_return_fetch_220 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+211).toBitVec slicePayloadReturnBytes) :
    fetchF mem (base+220) = some ⟨2,.instruction (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (211+.ofNat 9 : Int64) = 220 by decide] using
    fetchWith_of_loaded_at decodeF hc 9 (by decide) (by rfl)

theorem slice_payload_return_fetch_222 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+211).toBitVec slicePayloadReturnBytes) :
    fetchF mem (base+222) = some ⟨2,.instruction (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (211+.ofNat 11 : Int64) = 222 by decide] using
    fetchWith_of_loaded_at decodeF hc 11 (by decide) (by rfl)

theorem slice_payload_return_fetch_224 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+211).toBitVec slicePayloadReturnBytes) :
    fetchF mem (base+224) = some ⟨1,.instruction (.regular .W64 .W64 (.ret))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (211+.ofNat 13 : Int64) = 224 by decide] using
    fetchWith_of_loaded_at decodeF hc 13 (by decide) (by rfl)

end Mochi.Machine.Mmap
