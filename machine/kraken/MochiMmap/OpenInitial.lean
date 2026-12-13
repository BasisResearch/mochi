import MochiMmap.OpenTag
import MochiMmap.Lea

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def openInitialBytes (large : Bool) : List UInt8 :=
  if large then [0xeb,0x2c] else [0x4c,0x8d,0x65,0x20,0xeb,0x27]

def openInitialData (large : Bool) (d : MachineData) : MachineData :=
  if large then d else { d with regs := { d.regs with r12 := .ofBitVec (d.regs.rbp.toBitVec+32#64) } }

theorem open_initial_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openInitialBytes large)) :
    fetchG fsBase mem pc = some
      (if large then ⟨2,.branch none (pc+46)⟩
       else ⟨4,plain .W64 (.lea (.low .r12 .W64) (Mochi.Machine.Mmap.memory .rbp 32))⟩) := by
  cases large with
  | false =>
    simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)
  | true =>
    have h := fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide)
      (d := ⟨2,.branch none ((pc+.ofNat 0)+2+44)⟩) (by rfl)
    simpa only [fetchG,↓reduceIte,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero,Int64.add_assoc,
      show (2+44 : Int64)=46 by decide] using h

theorem open_initial_fetch_4 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openInitialBytes false)) :
    fetchG fsBase mem (pc+4) = some ⟨2,.branch none (pc+45)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by decide)
    (d := ⟨2,.branch none ((pc+.ofNat 4)+2+39)⟩) (by rfl)
  simpa only [fetchG,show (.ofNat 4 : Int64)=4 by rfl,Int64.add_assoc,
    show (4+(2+39) : Int64)=45 by decide] using h

theorem open_initial_tag_target (large : Bool) (pc : Int64) :
    openTagTarget large (pc+.ofNat (if large then 46 else 45)) = pc+8 := by
  cases large <;> simp only [openTagTarget,Bool.false_eq_true,↓reduceIte,Int64.sub_eq_add_neg,
    Int64.add_assoc,show (Int64.ofNat 45+ -Int64.ofNat 37)=8 by decide,
    show (Int64.ofNat 46+ -Int64.ofNat 38)=8 by decide]

/-- The actual post-once entry reaches the first open argument block after
checking the live string tag and preparing the small layout's C-string pointer. -/
theorem open_initial_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcodeInitial : ∀ e : MachineData, ∀ off : Nat, off ∈ (if large then [0] else [0,4]) →
      BytesAt e.dmem pc.toBitVec (openInitialBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcodeTag : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+.ofNat (if large then 46 else 45)).toBitVec (openTagBytes large) →
      execute ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat off⟩ =
        stepWith (fetchG fsBase) ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat off⟩)
    (hcInitial : BytesAt d.dmem pc.toBitVec (openInitialBytes large))
    (hcTag : BytesAt d.dmem (pc+.ofNat (if large then 46 else 45)).toBitVec (openTagBytes large))
    (hsInitial : ∀ off : Nat, off ∈ (if large then [0] else [0,4]) → pc+.ofNat off ≠ stop)
    (hsTag : ∀ off : Nat, off ∈ [0,4] → (pc+.ofNat (if large then 46 else 45))+.ofNat off ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1 = some 249)
    (cont : runsWith execute stop post fuel
      ⟨{ openInitialData large d with status := ⟨false,true,false,true,false,false⟩ },pc+8⟩) :
    runsWith execute stop post (fuel+(if large then 3 else 4)) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcodeInitial d 0 (by cases large <;> decide) hcInitial
  have hs0 : pc ≠ stop := by simpa using hsInitial 0 (by cases large <;> decide)
  cases large with
  | false =>
    refine runsWith_step h0 hs0 (open_initial_fetch_0 false fsBase pc hcInitial) ?_
    simp only [Bool.false_eq_true,↓reduceIte,Encoding.plain]
    change (instruction ⟨4,regular .W64
      (.lea (.low .r12 .W64) (Mochi.Machine.Mmap.memory .rbp 32))⟩ ⟨d,pc⟩).All _
    rw [lea64_all]
    simp only [base_address,Reg64s.get64,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
    refine runsWith_step (hcodeInitial _ 4 (by decide) hcInitial) (hsInitial 4 (by decide))
      (open_initial_fetch_4 fsBase pc hcInitial) ?_
    simp only [instruction,Effects.All]
    refine open_tag_loaded execute false fsBase (openInitialData false d) (pc+45) stop fuel post
      hcodeTag hcTag hsTag htag ?_
    rw [show openTagTarget false (pc+45)=pc+8 from open_initial_tag_target false pc]
    exact cont
  | true =>
    refine runsWith_step h0 hs0 (open_initial_fetch_0 true fsBase pc hcInitial) ?_
    simp only [↓reduceIte,instruction,Effects.All]
    refine open_tag_loaded execute true fsBase d (pc+46) stop fuel post hcodeTag hcTag hsTag htag ?_
    rw [show openTagTarget true (pc+46)=pc+8 from open_initial_tag_target true pc]
    exact cont

end Mochi.Machine.Mmap
