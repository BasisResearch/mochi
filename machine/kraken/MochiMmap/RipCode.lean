import MochiMmap.Rel32

namespace Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- RIP-relative addressing consumes exactly the supplied signed displacement. -/
theorem memory_rip_of_unsigned (p : Prefix) (bytes tail : List UInt8) (value : Nat)
    (hu : unsigned 4 bytes = some (value,tail)) :
    memory p 0 5 bytes =
      some (⟨some .rip,none,.int64 (.ofInt (signed 32 value))⟩,4,tail) := by
  change (do
    let (v,rest) ← unsigned 4 bytes
    pure ((⟨some .rip,none,.int64 (.ofInt (signed 32 v))⟩ : AddrExpr),4,rest)) = _
  rw [hu]
  rfl

/-- The fixed opcode and register fields retain the supplied address parse. -/
theorem raw_rip_lea_rsi_of_memory (pc : Int64) (bytes tail : List UInt8)
    (addr : AddrExpr) (n : Nat)
    (hm : memory ⟨1,true,false,1,0,0,0⟩ 0 5 bytes = some (addr,n,tail)) :
    raw pc (0x48::0x8d::0x35::bytes) =
      some (⟨3+n,plain .W64 (.lea (.low .rsi .W64) addr)⟩,tail) := by
  change ((memory ⟨1,true,false,1,0,0,0⟩ 0 5 bytes).bind
    (fun (a,k,rest) => some (plain .W64 (.lea (.low .rsi .W64) a),k,rest))).map
      (fun (kind,k,rest) => ((⟨1+2+k,kind⟩ : Decoded),rest)) = _
  rw [hm]
  rfl

/-- The complete decoder retains every four-byte RSI displacement. -/
theorem decodeF_rip_lea_rsi (pc : Int64) (a b c d : UInt8) :
    decodeF pc [0x48,0x8d,0x35,a,b,c,d] =
      some (⟨7,plain .W64 (.lea (.low .rsi .W64)
        ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)⟩,[]) := by
  apply decodeF_eq_of_some
  apply decodeE_eq_of_some
  apply decodeD_eq_of_some
  apply decodeC_eq_of_some
  let value := ((([a,b,c,d].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)
  have hu : unsigned 4 [a,b,c,d] = some (value,[]) := by rfl
  have hm := memory_rip_of_unsigned ⟨1,true,false,1,0,0,0⟩ [a,b,c,d] [] value hu
  have hr := raw_rip_lea_rsi_of_memory pc [a,b,c,d] [] _ 4 hm
  rw [decodeOne,hr]
  rfl

/-- The fixed opcode and register fields retain the supplied address parse. -/
theorem raw_rip_lea_rdi_of_memory (pc : Int64) (bytes tail : List UInt8)
    (addr : AddrExpr) (n : Nat)
    (hm : memory ⟨1,true,false,1,0,0,0⟩ 0 5 bytes = some (addr,n,tail)) :
    raw pc (0x48::0x8d::0x3d::bytes) =
      some (⟨3+n,plain .W64 (.lea (.low .rdi .W64) addr)⟩,tail) := by
  change ((memory ⟨1,true,false,1,0,0,0⟩ 0 5 bytes).bind
    (fun (a,k,rest) => some (plain .W64 (.lea (.low .rdi .W64) a),k,rest))).map
      (fun (kind,k,rest) => ((⟨1+2+k,kind⟩ : Decoded),rest)) = _
  rw [hm]
  rfl

/-- The complete decoder retains every four-byte RSI displacement. -/
theorem decodeF_rip_lea_rdi (pc : Int64) (a b c d : UInt8) :
    decodeF pc [0x48,0x8d,0x3d,a,b,c,d] =
      some (⟨7,plain .W64 (.lea (.low .rdi .W64)
        ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)⟩,[]) := by
  apply decodeF_eq_of_some
  apply decodeE_eq_of_some
  apply decodeD_eq_of_some
  apply decodeC_eq_of_some
  let value := ((([a,b,c,d].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)
  have hu : unsigned 4 [a,b,c,d] = some (value,[]) := by rfl
  have hm := memory_rip_of_unsigned ⟨1,true,false,1,0,0,0⟩ [a,b,c,d] [] value hu
  have hr := raw_rip_lea_rdi_of_memory pc [a,b,c,d] [] _ 4 hm
  rw [decodeOne,hr]
  rfl

theorem raw_rip_mov_rax_of_memory (pc : Int64) (bytes tail : List UInt8)
    (addr : AddrExpr) (n : Nat)
    (hm : memory ⟨1,true,false,1,0,0,0⟩ 0 5 bytes = some (addr,n,tail)) :
    raw pc (0x48::0x89::0x05::bytes) =
      some (⟨3+n,plain .W64 (.mov (.mem addr) (.reg (.low .rax .W64)))⟩,tail) := by
  have hrm : rmOperand ⟨1,true,false,1,0,0,0⟩ .W64 0 5 bytes =
      some (.mem addr,n,tail) := by
    change (memory ⟨1,true,false,1,0,0,0⟩ 0 5 bytes).map
      (fun (a,k,rest) => ((.mem a : RegOrMem .W64),k,rest)) = _
    rw [hm]
    rfl
  change ((rmOperand ⟨1,true,false,1,0,0,0⟩ .W64 0 5 bytes).bind
    (fun (other,k,rest) => some (plain .W64 (.mov other (.reg (.low .rax .W64))),k,rest))).map
      (fun (kind,k,rest) => ((⟨1+2+k,kind⟩ : Decoded),rest)) = _
  rw [hrm]
  rfl

theorem decodeF_rip_mov_rax (pc : Int64) (a b c d : UInt8) :
    decodeF pc [0x48,0x89,0x05,a,b,c,d] =
      some (⟨7,plain .W64 (.mov
        (.mem ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)
        (.reg (.low .rax .W64)))⟩,[]) := by
  apply decodeF_eq_of_some
  apply decodeE_eq_of_some
  apply decodeD_eq_of_some
  apply decodeC_eq_of_some
  let value := ((([a,b,c,d].take 4).mapIdx (fun i b => b.toNat * 256^i)).sum)
  have hu : unsigned 4 [a,b,c,d] = some (value,[]) := by rfl
  have hm := memory_rip_of_unsigned ⟨1,true,false,1,0,0,0⟩ [a,b,c,d] [] value hu
  have hr := raw_rip_mov_rax_of_memory pc [a,b,c,d] [] _ 4 hm
  rw [decodeOne,hr]
  rfl

end Mochi.Machine.Mmap.Encoding

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- Seven loaded instruction bytes can be fetched from the supplied decoder
results for every strict prefix and the complete instruction. -/
theorem fetchWith_seven (decode : ByteDecoder) {mem : DataMem} (pc : Int64)
    (x y z a b c d : UInt8) (decoded : Decoded)
    (hc : BytesAt mem pc.toBitVec [x,y,z,a,b,c,d])
    (h0 : decode pc [] = none)
    (h1 : decode pc [x] = none)
    (h2 : decode pc [x,y] = none)
    (h3 : decode pc [x,y,z] = none)
    (h4 : decode pc [x,y,z,a] = none)
    (h5 : decode pc [x,y,z,a,b] = none)
    (h6 : decode pc [x,y,z,a,b,c] = none)
    (h7 : decode pc [x,y,z,a,b,c,d] = some (decoded,[])) :
    fetchWith decode mem pc = some decoded := by
  have hf : fetchAuxWith decode (fun i => ([x,y,z,a,b,c,d].drop 0)[i]?)
      (pc+0) 15 [] = some decoded := by
    simp [fetchAuxWith,exactWith,h0,h1,h2,h3,h4,h5,h6,h7]
  simpa only [show Int64.ofNat 0 = 0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decode hc 0 (by simp) hf

theorem rip_lea_rsi_fetch {mem : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt mem pc.toBitVec [0x48,0x8d,0x35,a,b,c,d]) :
    fetchF mem pc = some ⟨7,plain .W64 (.lea (.low .rsi .W64) ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)⟩ := by
  exact fetchWith_seven decodeF pc 0x48 0x8d 0x35 a b c d
    ⟨7,plain .W64 (.lea (.low .rsi .W64) ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)⟩ hc
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (decodeF_rip_lea_rsi pc a b c d)

theorem rip_lea_rdi_fetch {mem : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt mem pc.toBitVec [0x48,0x8d,0x3d,a,b,c,d]) :
    fetchF mem pc = some ⟨7,plain .W64 (.lea (.low .rdi .W64) ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)⟩ := by
  exact fetchWith_seven decodeF pc 0x48 0x8d 0x3d a b c d
    ⟨7,plain .W64 (.lea (.low .rdi .W64) ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)⟩ hc
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (decodeF_rip_lea_rdi pc a b c d)

theorem rip_mov_rax_fetch {mem : DataMem} (pc : Int64) (a b c d : UInt8)
    (hc : BytesAt mem pc.toBitVec [0x48,0x89,0x05,a,b,c,d]) :
    fetchF mem pc = some ⟨7,plain .W64 (.mov (.mem ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩) (.reg (.low .rax .W64)))⟩ := by
  exact fetchWith_seven decodeF pc 0x48 0x89 0x05 a b c d
    ⟨7,plain .W64 (.mov (.mem ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩) (.reg (.low .rax .W64)))⟩ hc
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (decodeF_rip_mov_rax pc a b c d)

end Mochi.Machine.Mmap
