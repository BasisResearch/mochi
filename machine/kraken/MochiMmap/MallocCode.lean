import MochiMmap.CanaryBase
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def mallocArgsBytes : List UInt8 := [0xbf,0x20,0,0,0]

def mallocResultBytes (large : Bool) : List UInt8 :=
  [0x49,0x89,0xc5,0x48,0x85,0xc0,0x0f,0x84,if large then 8 else 2,2,0,0]

def mallocResultTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 532 else 526)

theorem malloc_args_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mallocArgsBytes) :
    fetchG fsBase mem pc = some ⟨5,plain .W32 (.mov (reg .rdi .W32) (.imm (.int64 32)))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

/-- The real malloc argument is the complete thirty-two-byte map struct. -/
theorem malloc_args_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec mallocArgsBytes) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨{ d with regs := { d.regs with rdi := 32 } },pc+5⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (malloc_args_fetch fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  exact cont

theorem malloc_result_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mallocResultBytes large)) :
    fetchG fsBase mem pc = some ⟨3,plain .W64 (.mov (reg .r13 .W64) (operand .rax .W64))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem malloc_result_fetch_3 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mallocResultBytes large)) :
    fetchG fsBase mem (pc+3) = some ⟨3,plain .W64 (.test (reg .rax .W64) (operand .rax .W64))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide) (by rfl)

theorem malloc_result_fetch_6 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mallocResultBytes large)) :
    fetchG fsBase mem (pc+6) = some ⟨6,.branch (some .z) (mallocResultTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 6 (by simp [mallocResultBytes])
    (d := ⟨6,.branch (some .z) ((pc+.ofNat 6)+6+.ofNat (if large then 520 else 514))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,mallocResultTarget,Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show (.ofNat 6 : Int64)=6 by rfl,
    show (6+(6+Int64.ofNat 520) : Int64)=Int64.ofNat 532 by decide,
    show (6+(6+Int64.ofNat 514) : Int64)=Int64.ofNat 526 by decide] using h

/-- The fetched malloc decision copies every pointer bit into R13 and
branches to allocation failure exactly for the null pointer. -/
theorem malloc_result_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem pc.toBitVec (mallocResultBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mallocResultBytes large))
    (hs : ∀ off : Nat, off ∈ [0,3,6] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{ d with
        regs := { d.regs with r13 := d.regs.rax }
        status := StatusFlags.from_result d.regs.rax.toBitVec ⟨false,af,false⟩ },
        if d.regs.rax.toBitVec == 0#64 then mallocResultTarget large pc else pc+12⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (malloc_result_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (malloc_result_fetch_3 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 6 (by decide) hc) (hs 6 (by decide))
    (malloc_result_fetch_6 large fsBase pc hc) ?_
  cases hz : (d.regs.rax.toBitVec == 0#64) <;>
    simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,hz,Int64.add_assoc] using cont af

end Mochi.Machine.Mmap
