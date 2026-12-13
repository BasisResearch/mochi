import MochiMmap.CanaryBase
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The emitted open return test for each constructor layout. -/
def openResultBytes (large : Bool) : List UInt8 :=
  [0x89,0xc3,0x85,0xc0,0x79,if large then 0x52 else 0x53]

def openResultTarget (large : Bool) (pc : Int64) : Int64 :=
  pc + .ofNat (if large then 88 else 89)

theorem open_result_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openResultBytes large)) :
    fetchG fsBase mem pc = some ⟨2,plain .W32 (.mov (reg .rbx .W32) (operand .rax .W32))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem open_result_fetch_2 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openResultBytes large)) :
    fetchG fsBase mem (pc+2) = some ⟨2,plain .W32 (.test (reg .rax .W32) (operand .rax .W32))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 2 (by decide) (by rfl)

theorem open_result_fetch_4 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openResultBytes large)) :
    fetchG fsBase mem (pc+4) = some ⟨2,.branch (some .ns) (openResultTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by simp [openResultBytes])
    (d := ⟨2,.branch (some .ns) ((pc+.ofNat 4)+2+.ofNat (if large then 82 else 83))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,openResultTarget,Int64.add_assoc,
    show (.ofNat 4 : Int64)=4 by rfl,Bool.false_eq_true,↓reduceIte,
    show (4+(2+.ofNat 83) : Int64)=.ofNat 89 by decide,
    show (4+(2+.ofNat 82) : Int64)=.ofNat 88 by decide] using h

/-- The exact three emitted instructions preserve every RAX bit, zero-extend
EAX into RBX, and branch using the signed low 32-bit libc result. -/
theorem open_result_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,4] →
      BytesAt e.dmem pc.toBitVec (openResultBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openResultBytes large))
    (hs : ∀ off : Nat, off ∈ [0,2,4] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{ d with
        regs := { d.regs with rbx := .ofBitVec ((d.regs.rax.toBitVec.take 32).zeroExtend 64) }
        status := StatusFlags.from_result (d.regs.rax.toBitVec.take 32)
          ⟨false,af,false⟩ },
        if (d.regs.rax.toBitVec.take 32).msb then pc+6 else openResultTarget large pc⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (open_result_fetch_0 large fsBase pc hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 2 (by decide) hc) (hs 2 (by decide))
    (open_result_fetch_2 large fsBase pc hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (open_result_fetch_4 large fsBase pc hc) ?_
  simp only [instruction,CondCode.interp,Reg64s.get_low_W32,Reg64s.get64,
    BitVec.and_self,Bool.and_self,Int64.add_assoc,
    show (.ofNat 2 : Int64)=2 by rfl,show (2+(2+2) : Int64)=6 by decide]
  cases hsign : (d.regs.rax.toBitVec.take 32).msb <;>
    simpa [Effects.All,StatusFlags.from_result,hsign] using cont af

end Mochi.Machine.Mmap
