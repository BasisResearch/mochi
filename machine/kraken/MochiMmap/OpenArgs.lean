import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.Lea

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def openArgsBytes (large : Bool) : List UInt8 :=
  [0xbe,0,0,8,0] ++ (if large then [0x48,0x8d,0x7d,0x20] else [0x4c,0x89,0xe7]) ++ [0x31,0xc0]

def openArgsData (d : MachineData) (af : Bool) : MachineData :=
  { d with
    regs := { d.regs with rax := 0, rdi := .ofBitVec (d.regs.rbp.toBitVec+32#64), rsi := 0x80000 }
    status := ⟨false,true,af,true,false,false⟩ }

theorem open_args_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openArgsBytes large)) :
    fetchG fsBase mem pc = some ⟨5,plain .W32 (.mov (reg .rsi .W32) (.imm (.int64 0x80000)))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem open_args_fetch_5 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openArgsBytes large)) :
    fetchG fsBase mem (pc+5) = some
      (if large then ⟨4,plain .W64 (.lea (.low .rdi .W64) (Mochi.Machine.Mmap.memory .rbp 32))⟩
       else ⟨3,plain .W64 (.mov (reg .rdi .W64) (operand .r12 .W64))⟩) := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 5 (by decide) (by rfl)

theorem open_args_fetch_xor (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openArgsBytes large)) :
    fetchG fsBase mem (pc+.ofNat (if large then 9 else 8)) =
      some ⟨2,plain .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc _ (by decide) (by rfl)

/-- The fetched preparation sets the exact libc open inputs, retaining RAM,
vectors, the path object and every other register. -/
theorem open_args_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,if large then 9 else 8] →
      BytesAt e.dmem pc.toBitVec (openArgsBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openArgsBytes large))
    (hs : ∀ off : Nat, off ∈ [0,5,if large then 9 else 8] → pc+.ofNat off ≠ stop)
    (hCString : large = false → d.regs.r12.toBitVec = d.regs.rbp.toBitVec+32#64)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨openArgsData d af,pc+.ofNat (if large then 11 else 10)⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by simp) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by simp)
  refine runsWith_step h0 hs0 (open_args_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  cases large with
  | false =>
    refine runsWith_step (hcode _ 5 (by decide) hc) (hs 5 (by decide))
      (open_args_fetch_5 false fsBase pc hc) ?_
    simp only [Bool.false_eq_true,↓reduceIte,Encoding.plain]
    simp_mmap_at
    refine runsWith_step (hcode _ 8 (by decide) hc) (hs 8 (by decide))
      (open_args_fetch_xor false fsBase pc hc) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    intro af
    have hptr : d.regs.r12 = d.regs.rbp+32 := UInt64.toBitVec_inj.mp (hCString rfl)
    simpa [openArgsData,hptr,Reg64s.get_low_W32,Reg64s.get64,
      BitVec.cpop_,BitVec.cpopNatRec_,BitVec.take,BitVec.signed,BitVec.toInt] using cont af
  | true =>
    refine runsWith_step (hcode _ 5 (by decide) hc) (hs 5 (by decide))
      (open_args_fetch_5 true fsBase pc hc) ?_
    simp only [↓reduceIte]
    change (instruction ⟨4,regular .W64
      (.lea (.low .rdi .W64) (Mochi.Machine.Mmap.memory .rbp 32))⟩ ⟨_,pc+5⟩).All _
    rw [lea64_all]
    simp only [base_address,Reg64s.get64,MachineData.setReg,Reg64s.set_low_W64,
      Reg64s.set64,Int64.add_assoc,show (.ofNat 4 : Int64)=4 by rfl,
      show (5+4 : Int64)=9 by decide]
    refine runsWith_step (hcode _ 9 (by decide) hc) (hs 9 (by decide))
      (open_args_fetch_xor true fsBase pc hc) ?_
    simp only [Encoding.plain]
    simp_mmap_at
    intro af
    simpa [openArgsData,Reg64s.get_low_W32,Reg64s.get64,
      BitVec.cpop_,BitVec.cpopNatRec_,BitVec.take,BitVec.signed,BitVec.toInt] using cont af

end Mochi.Machine.Mmap
