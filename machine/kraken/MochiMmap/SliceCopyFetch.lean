import MochiMmap.SliceCopyCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_copy_fetch_128 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+128) = some ⟨4,.instruction (.regular .W64 .W64
      (.lea .rsi ⟨some (.reg .r12),some ⟨.rbx,.W8⟩,.int64 0⟩))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (128+.ofNat 0 : Int64)=128 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨4,.instruction (.regular .W64 .W64
      (.lea .rsi ⟨some (.reg .r12),some ⟨.rbx,.W8⟩,.int64 0⟩))⟩) (by rfl)

theorem slice_copy_fetch_132 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+132) = some ⟨4,.instruction (.regular .W64 .W64
      (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 15))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (128+.ofNat 4 : Int64)=132 by decide] using
    fetchWith_of_loaded_at decodeF hc 4 (by decide) (d := ⟨4,.instruction (.regular .W64 .W64
      (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 15))))⟩) (by rfl)

theorem slice_copy_fetch_136 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+136) = some ⟨2,.branch (some .a) (base+176)⟩ := by
  have h := fetchWith_of_loaded_at decodeF hc 8 (by decide)
    (d := ⟨2,.branch (some .a) (((base+128)+.ofNat 8)+2+38)⟩) (by rfl)
  simpa only [fetchF,Int64.add_assoc,show (136+(2+38) : Int64)=176 by decide,
    show (128+.ofNat 8 : Int64)=136 by decide,show (.ofNat 0 : Int64)=0 by rfl] using h

theorem slice_copy_fetch_138 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+138) = some ⟨5,.instruction (.regular .W64 .W32
      (.movzx (w' := .W8) (.reg (.low .rax .W32)) (.mem ⟨some (.reg .rdx),some ⟨.rbx,.W8⟩,.int64 16⟩)))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (128+.ofNat 10 : Int64)=138 by decide] using
    fetchWith_of_loaded_at decodeF hc 10 (by decide) (d := ⟨5,.instruction (.regular .W64 .W32
      (.movzx (w' := .W8) (.reg (.low .rax .W32)) (.mem ⟨some (.reg .rdx),some ⟨.rbx,.W8⟩,.int64 16⟩)))⟩) (by rfl)

theorem slice_copy_fetch_143 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+143) = some ⟨4,.instruction (.regular .W64 .W8
      (.mov (.mem ⟨some (.reg .rcx),some ⟨.rbx,.W8⟩,.int64 24⟩) (.regOrMem (.reg (.low .rax .W8)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (128+.ofNat 15 : Int64)=143 by decide] using
    fetchWith_of_loaded_at decodeF hc 15 (by decide) (d := ⟨4,.instruction (.regular .W64 .W8
      (.mov (.mem ⟨some (.reg .rcx),some ⟨.rbx,.W8⟩,.int64 24⟩) (.regOrMem (.reg (.low .rax .W8)))))⟩) (by rfl)

theorem slice_copy_fetch_147 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+147) = some ⟨4,.instruction (.regular .W64 .W64
      (.add (.reg (.low .rbx .W64)) (.imm (.int64 1))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (128+.ofNat 19 : Int64)=147 by decide] using
    fetchWith_of_loaded_at decodeF hc 19 (by decide) (d := ⟨4,.instruction (.regular .W64 .W64
      (.add (.reg (.low .rbx .W64)) (.imm (.int64 1))))⟩) (by rfl)

theorem slice_copy_fetch_151 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+151) = some ⟨3,.instruction (.regular .W64 .W64
      (.cmp (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rbx .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (128+.ofNat 23 : Int64)=151 by decide] using
    fetchWith_of_loaded_at decodeF hc 23 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64
      (.cmp (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rbx .W64)))))⟩) (by rfl)

theorem slice_copy_fetch_154 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+128).toBitVec sliceCopyLoopBytes) :
    fetchF mem (base+154) = some ⟨2,.branch (some .nz) (base+128)⟩ := by
  have h := fetchWith_of_loaded_at decodeF hc 26 (by decide)
    (d := ⟨2,.branch (some .nz) (((base+128)+.ofNat 26)+2+(-28))⟩) (by rfl)
  simpa only [fetchF,Int64.add_assoc,show (154+(2+(-28)) : Int64)=128 by decide,
    show (128+.ofNat 26 : Int64)=154 by decide] using h

end Mochi.Machine.Mmap
