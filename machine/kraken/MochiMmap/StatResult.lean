import MochiMmap.CanaryBase
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def statResultBytes (large : Bool) : List UInt8 :=
  [0x85,0xc0,0x0f,0x85,if large then 4 else 0xfe,if large then 1 else 0,0,0]

def statResultTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 268 else 262)

theorem stat_result_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (statResultBytes large)) :
    fetchG fsBase mem pc = some ⟨2,plain .W32 (.test (reg .rax .W32) (operand .rax .W32))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem stat_result_fetch_2 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (statResultBytes large)) :
    fetchG fsBase mem (pc+2) = some ⟨6,.branch (some .nz) (statResultTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 2 (by simp [statResultBytes])
    (d := ⟨6,.branch (some .nz) ((pc+.ofNat 2)+6+.ofNat (if large then 260 else 254))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,statResultTarget,Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show (.ofNat 2 : Int64)=2 by rfl,
    show (2+(6+Int64.ofNat 260) : Int64)=Int64.ofNat 268 by decide,
    show (2+(6+Int64.ofNat 254) : Int64)=Int64.ofNat 262 by decide] using h

/-- The real fstat result test uses only EAX and retains all remaining data.
Zero reaches allocation and every nonzero int reaches the error branch. -/
theorem stat_result_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2] →
      BytesAt e.dmem pc.toBitVec (statResultBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (statResultBytes large))
    (hs : ∀ off : Nat, off ∈ [0,2] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{ d with status := StatusFlags.from_result (d.regs.rax.toBitVec.take 32) ⟨false,af,false⟩ },
        if d.regs.rax.toBitVec.take 32 == 0#32 then pc+8 else statResultTarget large pc⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (stat_result_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 2 (by decide) hc) (hs 2 (by decide))
    (stat_result_fetch_2 large fsBase pc hc) ?_
  cases hz : (d.regs.rax.toBitVec.take 32 == 0#32) <;>
    simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,hz,Int64.add_assoc] using cont af

end Mochi.Machine.Mmap
