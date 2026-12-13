import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.Lea

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def statPrepareBytes (large : Bool) : List UInt8 :=
  if large then [0x48,0x8d,0x74,0x24,0x10,0x89,0xc7]
  else [0x48,0x89,0xe6,0x89,0xc7]

def statPreparedData (large : Bool) (d : MachineData) : MachineData :=
  { d with regs := { d.regs with
    rsi := .ofBitVec (d.regs.rsp.toBitVec+BitVec.ofNat 64 (if large then 16 else 0))
    rdi := .ofBitVec ((d.regs.rax.toBitVec.take 32).zeroExtend 64) } }

theorem stat_prepare_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (statPrepareBytes large)) :
    fetchG fsBase mem pc = some
      (if large then ⟨5,plain .W64 (.lea (.low .rsi .W64) (Mochi.Machine.Mmap.memory .rsp 16))⟩
       else ⟨3,plain .W64 (.mov (reg .rsi .W64) (operand .rsp .W64))⟩) := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem stat_prepare_fetch_fd (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (statPrepareBytes large)) :
    fetchG fsBase mem (pc+.ofNat (if large then 5 else 3)) =
      some ⟨2,plain .W32 (.mov (reg .rdi .W32) (operand .rax .W32))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc _ (by decide) (by rfl)

/-- The two actual preparation instructions pass the precise low int descriptor
and layout-specific stat buffer, preserving flags, RAM, vectors and other GPRs. -/
theorem stat_prepare_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,if large then 5 else 3] →
      BytesAt e.dmem pc.toBitVec (statPrepareBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (statPrepareBytes large))
    (hs : ∀ off : Nat, off ∈ [0,if large then 5 else 3] → pc+.ofNat off ≠ stop)
    (cont : runsWith execute stop post fuel
      ⟨statPreparedData large d,pc+.ofNat (if large then 7 else 5)⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by simp) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by simp)
  refine runsWith_step h0 hs0 (stat_prepare_fetch_0 large fsBase pc hc) ?_
  cases large with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Encoding.plain]
    simp_mmap_at
    refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
      (stat_prepare_fetch_fd false fsBase pc hc) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    simpa [statPreparedData] using cont
  | true =>
    simp only [↓reduceIte]
    change (instruction ⟨5,regular .W64
      (.lea (.low .rsi .W64) (Mochi.Machine.Mmap.memory .rsp 16))⟩ ⟨d,pc⟩).All _
    rw [lea64_all]
    simp only [base_address,Reg64s.get64,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
    refine runsWith_step (hcode _ 5 (by decide) hc) (hs 5 (by decide))
      (stat_prepare_fetch_fd true fsBase pc hc) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    simpa [statPreparedData] using cont

end Mochi.Machine.Mmap
