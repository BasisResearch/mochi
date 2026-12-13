import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.MapHeaderWords
import MochiMmap.MapHeaderQwords
import MochiMmap.MemoryReadable
import MochiMmap.StoreWord
import MochiMmap.HeaderLayout

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def ioResultHeader (error : Bool) : UInt64 :=
  if error then 0x0101001000000001 else 0x0001001000000001

def ioResultHeaderBytes (error : Bool) : List UInt8 :=
  [1,0,0,0,16,0,1,if error then 1 else 0]

def ioResultWordsBytes (error : Bool) : List UInt8 :=
  [0x48,0xb9] ++ ioResultHeaderBytes error ++ [0x48,0x89,0x58,8,0x48,0x89,8]

def ioResultWordsData (error : Bool) (d : MachineData) : MachineData :=
  {d with
    regs := {d.regs with rcx := ioResultHeader error}
    dmem := Mem.storeInt (Mem.storeInt d.dmem (d.regs.rax.toBitVec+8#64) 8 d.regs.rbx.toBitVec.toInt)
      d.regs.rax.toBitVec 8 (ioResultHeader error).toBitVec.toInt}

theorem io_result_header_bytes (error : Bool) :
    Int.toBytes 8 (ioResultHeader error).toBitVec.toInt=ioResultHeaderBytes error := by
  cases error <;> decide

theorem io_result_words_fetch_0 (error : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (ioResultWordsBytes error)) :
    fetchG fsBase mem pc=some ⟨10,plain .W64
      (.mov (reg .rcx .W64) (.imm (.int64 (.ofBitVec (ioResultHeader error).toBitVec))))⟩ := by
  cases error <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem io_result_words_fetch_10 (error : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (ioResultWordsBytes error)) :
    fetchG fsBase mem (pc+10)=some ⟨4,plain .W64
      (.mov (.mem (Mochi.Machine.Mmap.memory .rax 8)) (operand .rbx .W64))⟩ := by
  cases error <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 10 (by decide) (by rfl)

theorem io_result_words_fetch_14 (error : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (ioResultWordsBytes error)) :
    fetchG fsBase mem (pc+14)=some ⟨3,plain .W64
      (.mov (.mem (Mochi.Machine.Mmap.memory .rax 0)) (operand .rcx .W64))⟩ := by
  cases error <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 14 (by decide) (by rfl)

/-- The exact stored header, payload pointer and constructor tag load back
from both emitted IO-result layouts. -/
theorem io_result_words_fields (error : Bool) (d : MachineData) :
    Mem.loadInt (ioResultWordsData error d).dmem d.regs.rax.toBitVec 8 = some ((ioResultHeader error).toNat : Int) ∧
    Mem.loadInt (ioResultWordsData error d).dmem (d.regs.rax.toBitVec+8#64) 8 = some (d.regs.rbx.toNat : Int) ∧
    Mem.loadInt (ioResultWordsData error d).dmem (d.regs.rax.toBitVec+7#64) 1 = some (if error then 1 else 0) := by
  let copiedPayload := Mem.storeInt d.dmem (d.regs.rax.toBitVec+8#64) 8 d.regs.rbx.toBitVec.toInt
  refine ⟨load_stored_u64 copiedPayload d.regs.rax.toBitVec (ioResultHeader error).toBitVec,?_,?_⟩
  · have hkeep := load_store_offsets_disjoint copiedPayload d.regs.rax.toBitVec 0 8 8 8
        (ioResultHeader error).toBitVec.toInt (by decide) (by decide) (Or.inl (by decide))
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hkeep
    exact hkeep.trans (load_stored_u64 d.dmem (d.regs.rax.toBitVec+8#64) d.regs.rbx.toBitVec)
  · have hbytes : Mem.loadBytes (ioResultWordsData error d).dmem d.regs.rax.toBitVec 8 = some (ioResultHeaderBytes error) := by
      change Mem.loadBytes (Mem.storeInt copiedPayload d.regs.rax.toBitVec 8 (ioResultHeader error).toBitVec.toInt)
        d.regs.rax.toBitVec 8 = _
      rw [Mem.storeInt,io_result_header_bytes]
      exact Mem.loadBytes_storeBytes copiedPayload d.regs.rax.toBitVec (ioResultHeaderBytes error)
        (by cases error <;> decide)
    have h := load_byte_of_load_bytes (ioResultWordsData error d).dmem d.regs.rax.toBitVec
      (ioResultHeaderBytes error) 8 7 hbytes (by cases error <;> decide)
    have hTag : ((ioResultHeaderBytes error)[7]?.getD 0).toNat = (if error then 1 else 0) := by
      cases error <;> decide
    rw [hTag] at h
    cases error <;> exact h

/-- The real MOVABS and both fetched stores install the exact IO-result
header and payload in three instructions, retaining every selected old byte. -/
theorem io_result_words_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (error : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64) (oldHead oldPayload : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem pc.toBitVec (ioResultWordsBytes error) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (ioResultWordsBytes error))
    (hCodeOwned : ∀ i, i < 17 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off ∈ [0,10,14] → pc+.ofNat off ≠ stop)
    (hHead : Mem.loadInt d.dmem d.regs.rax.toBitVec 8 = some oldHead)
    (hPayload : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 8 = some oldPayload)
    (cont : (∀ p, owned p → (ioResultWordsData error d).dmem.get? p=d.dmem.get? p) →
      runsWith execute stop post fuel ⟨ioResultWordsData error d,pc+17⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  let d1 := {d with regs := {d.regs with rcx := ioResultHeader error}}
  let d2 := {d1 with dmem := Mem.storeInt d.dmem (d.regs.rax.toBitVec+8#64) 8 d.regs.rbx.toBitVec.toInt}
  have hTailSeparate (p : BitVec 64) (hp : owned p) (i : Nat) (hi : i < 8) :
      p ≠ d.regs.rax.toBitVec+8#64+BitVec.ofNat 64 i := by
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hSeparate p hp (8+i) (by omega)
  have hFrameTail (p : BitVec 64) (hp : owned p) : d2.dmem.get? p=d.dmem.get? p :=
    Mem.get?_storeInt_of_ne d.dmem _ p 8 _ (hTailSeparate p hp)
  have hc2 : BytesAt d2.dmem pc.toBitVec (ioResultWordsBytes error) :=
    bytesAt_frame hFrameTail (fun i hi => hCodeOwned i (by cases error <;> simpa [ioResultWordsBytes,ioResultHeaderBytes] using hi)) hc
  obtain ⟨newHead,hHeadNew⟩ : ∃ word : Int, Mem.loadInt d2.dmem d.regs.rax.toBitVec 8=some word :=
    store_int_readable_word d.dmem _ _ 8 8 _ oldHead hHead
  have h0 : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by simpa using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (io_result_words_fetch_0 error fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  change runsWith execute stop post (fuel+2) ⟨d1,pc+10⟩
  refine runsWith_step (hcode d1 10 (by decide) hc) (hs 10 (by decide)) (io_result_words_fetch_10 error fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,show d1.regs.rax=d.regs.rax by rfl,show d1.dmem=d.dmem by rfl,hPayload,Effects.All]
  change runsWith execute stop post (fuel+1) ⟨d2,pc+14⟩
  refine runsWith_step (hcode d2 14 (by decide) hc2) (hs 14 (by decide)) (io_result_words_fetch_14 error fsBase pc hc2) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [MachineData.store,Width.bytes,show d2.regs.rax=d.regs.rax by rfl,hHeadNew,Effects.All]
  change runsWith execute stop post fuel ⟨ioResultWordsData error d,pc+17⟩
  apply cont
  intro p hp
  exact (Mem.get?_storeInt_of_ne d2.dmem d.regs.rax.toBitVec p 8 _ (fun i hi => hSeparate p hp i (by omega))).trans
    (hFrameTail p hp)

end Mochi.Machine.Mmap
