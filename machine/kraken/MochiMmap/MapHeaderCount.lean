import MochiMmap.CanaryBase
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def mapHeaderCountBytes : List UInt8 := [0x44,0x89,0xe2,0x41,0x83,0xec,1]

theorem map_header_count_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderCountBytes) :
    fetchG fsBase mem pc = some ⟨3,plain .W32 (.mov (reg .rdx .W32) (operand .r12 .W32))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_count_fetch_3 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderCountBytes) :
    fetchG fsBase mem (pc+3) = some ⟨4,plain .W32 (.sub (reg .r12 .W32) (.imm (.int64 1)))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide) (by rfl)

/-- The real bulk-copy entry saves the low count in EDX and subtracts one
from R12D, retaining all RAM, vectors and other registers. -/
theorem map_header_count_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec mapHeaderCountBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mapHeaderCountBytes)
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (cont : ∀ status : StatusFlags, runsWith execute stop post fuel
      ⟨{ d with
        regs := { d.regs with
          rdx := .ofBitVec ((d.regs.r12.toBitVec.take 32).zeroExtend 64)
          r12 := .ofBitVec (((d.regs.r12.toBitVec.take 32)-1#32).zeroExtend 64) }
        status := status },pc+7⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_count_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (map_header_count_fetch_3 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  exact cont _

/-- Header counts never lose bits through the emitted 32-bit move. -/
theorem header_count_low32 (count : UInt64) (h : count.toNat ≤ 16) :
    (count.toBitVec.take 32).zeroExtend 64 = count.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.take,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,UInt64.toNat_toBitVec]
  have hb := count.toNat_lt
  omega

theorem header_count_sub_one (count : UInt64) (hlo : 1 ≤ count.toNat) (hhi : count.toNat ≤ 16) :
    ((count.toBitVec.take 32)-1#32).zeroExtend 64 = BitVec.ofNat 64 (count.toNat-1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.take,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,BitVec.toNat_ofNat,UInt64.toNat_toBitVec]
  omega

/-- After the non-eight branch the aligned first-word loop has count eight. -/
theorem header_count_aligned (count : Nat) (hlo : 9 ≤ count) (hhi : count ≤ 16) :
    BitVec.ofNat 32 (count-1) &&& 0xfffffff8#32 = 8#32 := by
  have h : count=9 ∨ count=10 ∨ count=11 ∨ count=12 ∨ count=13 ∨ count=14 ∨ count=15 ∨ count=16 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def mapHeaderAlignBytes : List UInt8 := [0x41,0x83,0xe4,0xf8,0x31,0xd2]

theorem map_header_align_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderAlignBytes) :
    fetchG fsBase mem pc = some ⟨4,plain .W32 (.and (reg .r12 .W32) (.imm (.int64 (-8))))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_align_fetch_4 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderAlignBytes) :
    fetchG fsBase mem (pc+4) = some ⟨2,plain .W32 (.xor (reg .rdx .W32) (operand .rdx .W32))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by decide) (by rfl)

/-- The emitted alignment mask and zero counter retain all ordinary RAM,
vectors and remaining GPRs, including every undefined AF choice. -/
theorem map_header_align_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec mapHeaderAlignBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mapHeaderAlignBytes)
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{ d with
        regs := { d.regs with
          rdx := 0
          r12 := .ofBitVec (((d.regs.r12.toBitVec.take 32) &&& 0xfffffff8#32).zeroExtend 64) }
        status := ⟨false,true,af,true,false,false⟩ },pc+6⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_align_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af0
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (map_header_align_fetch_4 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  simpa [Reg64s.get_low_W32,Reg64s.get64,BitVec.cpop_,BitVec.cpopNatRec_,
    BitVec.take,BitVec.signed,BitVec.toInt] using cont af

def mapHeaderAdvanceBytes : List UInt8 := [0x89,0xd1,0x83,0xc2,8]

theorem map_header_advance_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderAdvanceBytes) :
    fetchG fsBase mem pc = some ⟨2,plain .W32 (.mov (reg .rcx .W32) (operand .rdx .W32))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_advance_fetch_2 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderAdvanceBytes) :
    fetchG fsBase mem (pc+2) = some ⟨3,plain .W32 (.add (reg .rdx .W32) (.imm (.int64 8)))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 2 (by decide) (by rfl)

/-- The first-word iteration saves the zero offset and advances EDX to
eight, so the proved aligned-count branch can finish after this iteration. -/
theorem map_header_advance_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2] →
      BytesAt e.dmem pc.toBitVec mapHeaderAdvanceBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mapHeaderAdvanceBytes)
    (hs : ∀ off : Nat, off ∈ [0,2] → pc+.ofNat off ≠ stop) (hdx : d.regs.rdx = 0)
    (cont : ∀ status : StatusFlags, runsWith execute stop post fuel
      ⟨{ d with regs := { d.regs with rcx := 0, rdx := 8 },status := status },pc+5⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_advance_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 2 (by decide) hc) (hs 2 (by decide))
    (map_header_advance_fetch_2 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simpa [hdx,Reg64s.get_low_W32,Reg64s.get64,BitVec.take] using cont _

end Mochi.Machine.Mmap
