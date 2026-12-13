import MochiMmap.Stack
import MochiMmap.CanaryBase
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Re-encoding a loaded little-endian word retains every source byte,
including when the register's signed interpretation is negative. -/
theorem loaded_word_bytes (bytes : List UInt8) :
    Int.toBytes bytes.length (BitVec.ofInt (8*bytes.length) (Int.ofBytes bytes)).toInt = bytes := by
  rw [BitVec.toInt_ofInt]
  have hpow : 2^(8*bytes.length) = (256 : Nat)^bytes.length := by
    rw [Nat.pow_mul]
  rw [hpow]
  exact Int.toBytes_bmod_ofBytes bytes.length bytes rfl

/-- A machine-width load followed by a store copies the complete byte list. -/
theorem store_loaded_word_bytes (mem : DataMem) (address : BitVec 64) (bytes : List UInt8)
    (hfit : bytes.length ≤ 2^64) :
    Mem.loadBytes (Mem.storeInt mem address bytes.length
      (BitVec.ofInt (8*bytes.length) (Int.ofBytes bytes)).toInt) address bytes.length = some bytes := by
  rw [Mem.storeInt,loaded_word_bytes]
  exact Mem.loadBytes_storeBytes mem address bytes hfit

theorem get_of_load_byte (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (h : Mem.loadInt mem address 1 = some (byte.toNat : Int)) : mem.get? address = some byte := by
  rw [Mem.loadInt_one] at h
  cases hg : mem.get? address with
  | none => simp only [hg,Option.map_none,reduceCtorEq] at h
  | some other =>
    simp only [hg,Option.map_some,Option.some.injEq,Int.natCast_inj] at h
    exact congrArg some (UInt8.toNat_inj.mp h)

/-- Scalar byte reads assemble the exact multi-byte word used by a load. -/
theorem load_bytes_of_byte_reads (mem : DataMem) (address : BitVec 64) (bytes : List UInt8)
    (h : ∀ i, i < bytes.length → Mem.loadInt mem (address+BitVec.ofNat 64 i) 1 =
      some ((bytes[i]?.getD 0).toNat : Int)) :
    Mem.loadBytes mem address bytes.length = some bytes := by
  have hget (i : Nat) (hi : i < bytes.length) :
      mem.get? (address+BitVec.ofNat 64 i) = bytes[i]? := by
    have hh := h i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at hh
    rw [List.getElem?_eq_getElem hi]
    exact get_of_load_byte mem _ bytes[i] hh
  unfold Mem.loadBytes
  rw [List.map_congr_left (fun i hi => hget i (List.mem_range.mp hi)),
    List.map_range_getElem?,List.allSome_map_some]

theorem load_int_of_byte_reads (mem : DataMem) (address : BitVec 64) (bytes : List UInt8)
    (h : ∀ i, i < bytes.length → Mem.loadInt mem (address+BitVec.ofNat 64 i) 1 =
      some ((bytes[i]?.getD 0).toNat : Int)) :
    Mem.loadInt mem address bytes.length = some (Int.ofBytes bytes) := by
  rw [Mem.loadInt,load_bytes_of_byte_reads mem address bytes h]
  rfl

/-- Every byte in a successful bulk load agrees with the loaded list. -/
theorem get_of_load_bytes (mem : DataMem) (address : BitVec 64) (bytes : List UInt8) (n : Nat)
    (h : Mem.loadBytes mem address n = some bytes) (i : Nat) (hi : i < bytes.length) :
    mem.get? (address+BitVec.ofNat 64 i) = bytes[i]? := by
  have hmap := List.allSome_eq_map_some h
  change (List.range n).map (fun j => mem.get? (address+BitVec.ofNat 64 j)) = bytes.map some at hmap
  have hlen : n = bytes.length := by
    have hh := congrArg List.length hmap
    simpa only [List.length_map,List.length_range] using hh
  have hin : i < n := by omega
  have hv := congrArg (fun l => l[i]?) hmap
  simpa [List.getElem?_map,List.getElem?_range,hin,List.getElem?_eq_getElem hi] using hv

def mapHeaderLastWordBytes : List UInt8 :=
  [0x48,0x8b,0x4c,0x10,0xf8,0x49,0x89,0x4c,0x15,8]

theorem map_header_last_word_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderLastWordBytes) :
    fetchG fsBase mem pc = some ⟨5,plain .W64 (.mov (reg .rcx .W64)
      (.regOrMem (.mem (indexed .rax .rdx (-8)))))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_last_word_fetch_5 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderLastWordBytes) :
    fetchG fsBase mem (pc+5) = some ⟨5,plain .W64 (.mov (.mem (indexed .r13 .rdx 8)) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 5 (by decide) (by rfl)

/-- The real last-eight-byte load/store copies all bits into the saved
header, retaining every selected byte outside that destination word. -/
theorem map_header_last_word_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64) (bytes : List UInt8) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5] →
      BytesAt e.dmem pc.toBitVec mapHeaderLastWordBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mapHeaderLastWordBytes)
    (hs : ∀ off : Nat, off ∈ [0,5] → pc+.ofNat off ≠ stop)
    (hlen : bytes.length = 8)
    (hread : Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.rdx.toBitVec-8#64) 8 = some (Int.ofBytes bytes))
    (hwrite : Mem.loadInt d.dmem (d.regs.r13.toBitVec+d.regs.rdx.toBitVec+8#64) 8 = some old)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.r13.toBitVec+d.regs.rdx.toBitVec+8#64+BitVec.ofNat 64 i)
    (cont : ∀ e : MachineData,
      e.regs = { d.regs with rcx := .ofBitVec (BitVec.ofInt 64 (Int.ofBytes bytes)) } →
      e.dmem = Mem.storeInt d.dmem (d.regs.r13.toBitVec+d.regs.rdx.toBitVec+8#64) 8
        (BitVec.ofInt 64 (Int.ofBytes bytes)).toInt →
      e.zmms = d.zmms → e.status = d.status →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      Mem.loadBytes e.dmem (d.regs.r13.toBitVec+d.regs.rdx.toBitVec+8#64) 8 = some bytes →
      runsWith execute stop post fuel ⟨e,pc+10⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have hreadEncoded : Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+d.regs.rdx.toBitVec+0xfffffffffffffff8#64) 8 = some (Int.ofBytes bytes) := by
    simpa only [BitVec.sub_eq_add_neg,show (-8#64) = 0xfffffffffffffff8#64 by decide] using hread
  have hcopy : Mem.loadBytes (Mem.storeInt d.dmem
      (d.regs.r13.toBitVec+d.regs.rdx.toBitVec+8#64) 8 (BitVec.ofInt 64 (Int.ofBytes bytes)).toInt)
      (d.regs.r13.toBitVec+d.regs.rdx.toBitVec+8#64) 8 = some bytes := by
    have h := store_loaded_word_bytes d.dmem (d.regs.r13.toBitVec+d.regs.rdx.toBitVec+8#64) bytes (by omega)
    rw [hlen] at h
    exact h
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_last_word_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  rw [hreadEncoded]
  simp only [Effects.All]
  refine runsWith_step (hcode _ 5 (by decide) hc) (hs 5 (by decide))
    (map_header_last_word_fetch_5 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,hwrite,Effects.All]
  apply cont
  · rfl
  · rfl
  · rfl
  · rfl
  · intro p hp
    exact Mem.get?_storeInt_of_ne d.dmem _ p 8 _ (hseparate p hp)
  · exact hcopy

def mapHeaderFirstWordBytes : List UInt8 :=
  [0x48,0x8b,0x34,8,0x49,0x89,0x74,0x0d,0x10]

theorem map_header_first_word_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderFirstWordBytes) :
    fetchG fsBase mem pc = some ⟨4,plain .W64 (.mov (reg .rsi .W64)
      (.regOrMem (.mem (indexed .rax .rcx 0))))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_first_word_fetch_4 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderFirstWordBytes) :
    fetchG fsBase mem (pc+4) = some ⟨5,plain .W64
      (.mov (.mem (indexed .r13 .rcx 16)) (operand .rsi .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by decide) (by rfl)

/-- The real first-word load/store copies its exact eight bytes into the
header and preserves selected RAM, flags and every GPR except RSI. -/
theorem map_header_first_word_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64) (bytes : List UInt8) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec mapHeaderFirstWordBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mapHeaderFirstWordBytes)
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (hlen : bytes.length = 8)
    (hread : Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.rcx.toBitVec) 8 = some (Int.ofBytes bytes))
    (hwrite : Mem.loadInt d.dmem (d.regs.r13.toBitVec+d.regs.rcx.toBitVec+16#64) 8 = some old)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.r13.toBitVec+d.regs.rcx.toBitVec+16#64+BitVec.ofNat 64 i)
    (cont : ∀ e : MachineData,
      e.regs = { d.regs with rsi := .ofBitVec (BitVec.ofInt 64 (Int.ofBytes bytes)) } →
      e.dmem = Mem.storeInt d.dmem (d.regs.r13.toBitVec+d.regs.rcx.toBitVec+16#64) 8
        (BitVec.ofInt 64 (Int.ofBytes bytes)).toInt →
      e.zmms = d.zmms → e.status = d.status →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      Mem.loadBytes e.dmem (d.regs.r13.toBitVec+d.regs.rcx.toBitVec+16#64) 8 = some bytes →
      runsWith execute stop post fuel ⟨e,pc+9⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have hcopy : Mem.loadBytes (Mem.storeInt d.dmem
      (d.regs.r13.toBitVec+d.regs.rcx.toBitVec+16#64) 8 (BitVec.ofInt 64 (Int.ofBytes bytes)).toInt)
      (d.regs.r13.toBitVec+d.regs.rcx.toBitVec+16#64) 8 = some bytes := by
    have h := store_loaded_word_bytes d.dmem (d.regs.r13.toBitVec+d.regs.rcx.toBitVec+16#64) bytes (by omega)
    rw [hlen] at h
    exact h
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_first_word_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [hread,Effects.All]
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (map_header_first_word_fetch_4 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,hwrite,Effects.All]
  apply cont
  · rfl
  · rfl
  · rfl
  · rfl
  · intro p hp
    exact Mem.get?_storeInt_of_ne d.dmem _ p 8 _ (hseparate p hp)
  · exact hcopy

end Mochi.Machine.Mmap

