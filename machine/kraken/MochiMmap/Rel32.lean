module

public import MochiMmap.U64
public import MochiMmap.DecodeD
public import MochiMmap.DecodeE
public import MochiMmap.DecodeF

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding

/-- The signed displacement field shared by the byte decoder and linker gate. -/
def rel32Offset (a b c d : UInt8) : Int64 :=
  .ofInt (Encoding.signed 32
    ((([a,b,c,d].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum))

/-- A relocated near jump, independent of the final ELF's link addresses. -/
theorem rel32_fetch {m : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt m pc.toBitVec [0xe9, a, b, c, d]) :
    fetchC m pc = some ⟨5, .branch none
      (pc + 5 + .ofInt (Encoding.signed 32
        ((([a,b,c,d].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)))⟩ := by
  have h : fetchAuxWith decodeC (fun i => ([0xe9, a,b,c,d].drop 0)[i]?)
      (pc + 0) 15 [] = some ⟨5, .branch none
        (pc + 5 + .ofInt (Encoding.signed 32
          ((([a,b,c,d].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)))⟩ := by
    change some (⟨5, .branch none
      ((pc + 0) + 5 + .ofInt (Encoding.signed 32
        ((([a,b,c,d].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)))⟩ : Decoded) = _
    simp only [Int64.add_zero]
  simpa only [fetchC, show Int64.ofNat 0 = 0 by rfl, Int64.add_zero] using (fetchWith_of_loaded_at decodeC hc 0 (by simp) h)

/-- A relocated direct CALL decoded from its five loaded bytes. -/
theorem rel32_call_fetch {mem : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt mem pc.toBitVec [0xe8,a,b,c,d]) :
    fetchD mem pc = some ⟨5, regular .W64 (.call (.rel (.int64 (rel32Offset a b c d))))⟩ := by
  have h : fetchAuxWith decodeD (fun i => ([0xe8,a,b,c,d].drop 0)[i]?)
      (pc+0) 15 [] = some ⟨5, regular .W64 (.call (.rel (.int64 (rel32Offset a b c d))))⟩ := by
    rfl
  simpa only [fetchD, show Int64.ofNat 0 = 0 by rfl, Int64.add_zero] using
    (fetchWith_of_loaded_at decodeD hc 0 (by simp) h)

/-- The additional accumulator decoder preserves relocated near jumps. -/
theorem rel32_jump_fetchE {mem : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt mem pc.toBitVec [0xe9,a,b,c,d]) :
    fetchE mem pc = some ⟨5, .branch none (pc+5+rel32Offset a b c d)⟩ := by
  have h : fetchAuxWith decodeE (fun i => ([0xe9,a,b,c,d].drop 0)[i]?)
      (pc+0) 15 [] = some ⟨5, .branch none (pc+5+rel32Offset a b c d)⟩ := by
    change some (⟨5, .branch none ((pc+0)+5+rel32Offset a b c d)⟩ : Decoded) = _
    simp only [Int64.add_zero]
  simpa only [fetchE, show Int64.ofNat 0 = 0 by rfl, Int64.add_zero] using
    fetchWith_of_loaded_at decodeE hc 0 (by simp) h

/-- Direct CALL decoding remains valid with the added stack-register forms. -/
theorem rel32_call_fetchF {mem : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt mem pc.toBitVec [0xe8,a,b,c,d]) :
    fetchF mem pc = some ⟨5, regular .W64 (.call (.rel (.int64 (rel32Offset a b c d))))⟩ := by
  have h : fetchAuxWith decodeF (fun i => ([0xe8,a,b,c,d].drop 0)[i]?)
      (pc+0) 15 [] = some ⟨5, regular .W64 (.call (.rel (.int64 (rel32Offset a b c d))))⟩ := by
    rfl
  simpa only [fetchF, show Int64.ofNat 0 = 0 by rfl, Int64.add_zero] using
    fetchWith_of_loaded_at decodeF hc 0 (by simp) h

/-- Direct tail-jump decoding remains valid with the stack-register forms. -/
theorem rel32_jump_fetchF {mem : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt mem pc.toBitVec [0xe9,a,b,c,d]) :
    fetchF mem pc = some ⟨5, .branch none (pc+5+rel32Offset a b c d)⟩ := by
  have h : fetchAuxWith decodeF (fun i => ([0xe9,a,b,c,d].drop 0)[i]?)
      (pc+0) 15 [] = some ⟨5, .branch none (pc+5+rel32Offset a b c d)⟩ := by
    change some (⟨5, .branch none ((pc+0)+5+rel32Offset a b c d)⟩ : Decoded) = _
    simp only [Int64.add_zero]
  simpa only [fetchF, show Int64.ofNat 0 = 0 by rfl, Int64.add_zero] using
    fetchWith_of_loaded_at decodeF hc 0 (by simp) h

end Mochi.Machine.Mmap
