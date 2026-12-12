import MochiMmap.SliceSetupCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_vex_setup_fetch_90 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+90).toBitVec sliceVexSetupBytes) :
    fetchF mem (base+90) = some ⟨3,.instruction (.regular .W64 .W64 (.test (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (90+.ofNat 0 : Int64)=90 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.test (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩) (by rfl)

theorem slice_vex_setup_fetch_95 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+90).toBitVec sliceVexSetupBytes) :
    fetchF mem (base+95) = some ⟨3,.instruction (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low .rbx .W32)) (.reg (.low .rbx .W8))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (90+.ofNat 5 : Int64)=95 by decide] using
    fetchWith_of_loaded_at decodeF hc 5 (by decide) (d := ⟨3,.instruction (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low .rbx .W32)) (.reg (.low .rbx .W8))))⟩) (by rfl)

theorem slice_vex_setup_fetch_98 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+90).toBitVec sliceVexSetupBytes) :
    fetchF mem (base+98) = some ⟨5,.instruction (.regular .W64 .W64 (.lea .rdx ⟨some (.reg .r13),some ⟨.r12,.W8⟩,.int64 0⟩))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (90+.ofNat 8 : Int64)=98 by decide] using
    fetchWith_of_loaded_at decodeF hc 8 (by decide) (d := ⟨5,.instruction (.regular .W64 .W64 (.lea .rdx ⟨some (.reg .r13),some ⟨.r12,.W8⟩,.int64 0⟩))⟩) (by rfl)

theorem slice_vex_setup_fetch_103 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+90).toBitVec sliceVexSetupBytes) :
    fetchF mem (base+103) = some ⟨3,.instruction (.regular .W64 .W32 (.nop 3))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (90+.ofNat 13 : Int64)=103 by decide] using
    fetchWith_of_loaded_at decodeF hc 13 (by decide) (d := ⟨3,.instruction (.regular .W64 .W32 (.nop 3))⟩) (by rfl)

theorem slice_vex_setup_fetch_106 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+90).toBitVec sliceVexSetupBytes) :
    fetchF mem (base+106) = some ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (90+.ofNat 16 : Int64)=106 by decide] using
    fetchWith_of_loaded_at decodeF hc 16 (by decide) (d := ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩) (by rfl)

theorem slice_vex_setup_fetch_117 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+90).toBitVec sliceVexSetupBytes) :
    fetchF mem (base+117) = some ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (90+.ofNat 27 : Int64)=117 by decide] using
    fetchWith_of_loaded_at decodeF hc 27 (by decide) (d := ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩) (by rfl)

theorem slice_vex_setup_fetch_93 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+90).toBitVec sliceVexSetupBytes) :
    fetchF mem (base+93) = some ⟨2,.branch (some .z) (base+156)⟩ := by
  have h := fetchWith_of_loaded_at decodeF hc 3 (by decide)
    (d := ⟨2,.branch (some .z) (((base+90)+.ofNat 3)+2+61)⟩) (by rfl)
  simpa only [fetchF,Int64.add_assoc,show (90+.ofNat 3 : Int64)=93 by decide,
    show (93+(2+61) : Int64)=156 by decide] using h

theorem slice_legacy_setup_fetch_89 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+89).toBitVec sliceLegacySetupBytes) :
    fetchF mem (base+89) = some ⟨3,.instruction (.regular .W64 .W64 (.test (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (89+.ofNat 0 : Int64)=89 by decide] using
    fetchWith_of_loaded_at decodeF hc 0 (by decide) (d := ⟨3,.instruction (.regular .W64 .W64 (.test (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rbp .W64)))))⟩) (by rfl)

theorem slice_legacy_setup_fetch_94 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+89).toBitVec sliceLegacySetupBytes) :
    fetchF mem (base+94) = some ⟨3,.instruction (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low .rbx .W32)) (.reg (.low .rbx .W8))))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (89+.ofNat 5 : Int64)=94 by decide] using
    fetchWith_of_loaded_at decodeF hc 5 (by decide) (d := ⟨3,.instruction (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low .rbx .W32)) (.reg (.low .rbx .W8))))⟩) (by rfl)

theorem slice_legacy_setup_fetch_97 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+89).toBitVec sliceLegacySetupBytes) :
    fetchF mem (base+97) = some ⟨5,.instruction (.regular .W64 .W64 (.lea .rdx ⟨some (.reg .r13),some ⟨.r12,.W8⟩,.int64 0⟩))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (89+.ofNat 8 : Int64)=97 by decide] using
    fetchWith_of_loaded_at decodeF hc 8 (by decide) (d := ⟨5,.instruction (.regular .W64 .W64 (.lea .rdx ⟨some (.reg .r13),some ⟨.r12,.W8⟩,.int64 0⟩))⟩) (by rfl)

theorem slice_legacy_setup_fetch_102 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+89).toBitVec sliceLegacySetupBytes) :
    fetchF mem (base+102) = some ⟨4,.instruction (.regular .W64 .W32 (.nop 4))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (89+.ofNat 13 : Int64)=102 by decide] using
    fetchWith_of_loaded_at decodeF hc 13 (by decide) (d := ⟨4,.instruction (.regular .W64 .W32 (.nop 4))⟩) (by rfl)

theorem slice_legacy_setup_fetch_106 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+89).toBitVec sliceLegacySetupBytes) :
    fetchF mem (base+106) = some ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (89+.ofNat 17 : Int64)=106 by decide] using
    fetchWith_of_loaded_at decodeF hc 17 (by decide) (d := ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩) (by rfl)

theorem slice_legacy_setup_fetch_117 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+89).toBitVec sliceLegacySetupBytes) :
    fetchF mem (base+117) = some ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩ := by
  simpa only [fetchF,Int64.add_assoc,show (89+.ofNat 28 : Int64)=117 by decide] using
    fetchWith_of_loaded_at decodeF hc 28 (by decide) (d := ⟨11,.instruction (.regular .W64 .W16 (.nop 11))⟩) (by rfl)

theorem slice_legacy_setup_fetch_92 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+89).toBitVec sliceLegacySetupBytes) :
    fetchF mem (base+92) = some ⟨2,.branch (some .z) (base+156)⟩ := by
  have h := fetchWith_of_loaded_at decodeF hc 3 (by decide)
    (d := ⟨2,.branch (some .z) (((base+89)+.ofNat 3)+2+62)⟩) (by rfl)
  simpa only [fetchF,Int64.add_assoc,show (89+.ofNat 3 : Int64)=92 by decide,
    show (92+(2+62) : Int64)=156 by decide] using h

end Mochi.Machine.Mmap
