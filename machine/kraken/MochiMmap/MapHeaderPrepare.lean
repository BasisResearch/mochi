import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.Stack
import MochiMmap.StoreWord
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def mapHeaderPrepareBytes : List UInt8 :=
  [0xba,0x10,0,0,0,0x49,0x89,0x45,0,0x49,0x39,0xd4,0x4c,0x0f,0x47,0xe2]

theorem map_header_prepare_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderPrepareBytes) :
    fetchG fsBase mem pc = some ⟨5,plain .W32 (.mov (reg .rdx .W32) (.imm (.int64 16)))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_prepare_fetch_5 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderPrepareBytes) :
    fetchG fsBase mem (pc+5) = some ⟨4,plain .W64
      (.mov (.mem (Mochi.Machine.Mmap.memory .r13 0)) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 5 (by decide) (by rfl)

theorem map_header_prepare_fetch_9 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderPrepareBytes) :
    fetchG fsBase mem (pc+9) = some ⟨3,plain .W64 (.cmp (reg .r12 .W64) (operand .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 9 (by decide) (by rfl)

theorem map_header_prepare_fetch_12 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderPrepareBytes) :
    fetchG fsBase mem (pc+12) = some ⟨4,plain .W64 (.cmovcc .a (.low .r12 .W64) (reg .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 12 (by decide) (by rfl)

/-- Four fetched instructions install the complete mapping pointer and
clamp the header count to min(file size, sixteen), preserving selected RAM. -/
theorem map_header_prepare_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,9,12] →
      BytesAt e.dmem pc.toBitVec mapHeaderPrepareBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mapHeaderPrepareBytes)
    (hCodeOwned : ∀ i, i < 16 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.r13.toBitVec+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off ∈ [0,5,9,12] → pc+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some old)
    (cont : ∀ e : MachineData,
      e.regs = { d.regs with rdx := 16, r12 := minWord d.regs.r12 16 } →
      e.dmem = Mem.storeInt d.dmem d.regs.r13.toBitVec 8 d.regs.rax.toBitVec.toInt →
      e.zmms = d.zmms →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      Mem.loadInt e.dmem d.regs.r13.toBitVec 8 = some (d.regs.rax.toNat : Int) →
      runsWith execute stop post fuel ⟨e,pc+16⟩) :
    runsWith execute stop post (fuel+4) ⟨d,pc⟩ := by
  let d1 := { d with regs := { d.regs with rdx := 16 } }
  let d2 := { d1 with dmem := Mem.storeInt d.dmem d.regs.r13.toBitVec 8 d.regs.rax.toBitVec.toInt }
  have hf (p : BitVec 64) (hp : owned p) : d2.dmem.get? p = d.dmem.get? p :=
    Mem.get?_storeInt_of_ne d.dmem d.regs.r13.toBitVec p 8 _ (hseparate p hp)
  have hc2 : BytesAt d2.dmem pc.toBitVec mapHeaderPrepareBytes := bytesAt_frame hf hCodeOwned hc
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_prepare_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  change runsWith execute stop post (fuel+3) ⟨d1,pc+5⟩
  refine runsWith_step (hcode d1 5 (by decide) hc) (hs 5 (by decide))
    (map_header_prepare_fetch_5 fsBase pc hc) ?_
  simp only [Encoding.plain]
  rw [mov64_rax_all_ram d1 (pc+5) 4 _ d.regs.r13.toBitVec old _
    (by simp [base_address,Reg64s.get64,d1]) hslot]
  simp only [Int64.add_assoc,show (.ofNat 4 : Int64)=4 by rfl,show (5+4 : Int64)=9 by decide]
  change runsWith execute stop post (fuel+2) ⟨d2,pc+9⟩
  refine runsWith_step (hcode d2 9 (by decide) hc2) (hs 9 (by decide))
    (map_header_prepare_fetch_9 fsBase pc hc2) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 12 (by decide) hc2) (hs 12 (by decide))
    (map_header_prepare_fetch_12 fsBase pc hc2) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  apply cont
  · simp only [d2,d1]
    rw [minWord_bits_a]
  · rfl
  · rfl
  · exact hf
  · exact load_stored_u64 d.dmem d.regs.r13.toBitVec d.regs.rax.toBitVec

end Mochi.Machine.Mmap
