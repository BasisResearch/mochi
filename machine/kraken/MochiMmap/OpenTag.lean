import MochiMmap.CanaryBase
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def openTagBytes (large : Bool) : List UInt8 :=
  [0x80,0x7d,0x07,0xf9,0x74,if large then 0xd4 else 0xd5]

def openTagTarget (large : Bool) (pc : Int64) : Int64 :=
  pc-.ofNat (if large then 38 else 37)

theorem open_tag_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openTagBytes large)) :
    fetchG fsBase mem pc = some ⟨4,plain .W8
      (.cmp (.mem (Mochi.Machine.Mmap.memory .rbp 7)) (.imm (.int64 (-7))))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem open_tag_fetch_4 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openTagBytes large)) :
    fetchG fsBase mem (pc+4) = some ⟨2,.branch (some .z) (openTagTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by simp [openTagBytes])
    (d := ⟨2,.branch (some .z) ((pc+.ofNat 4)+2+.ofInt (if large then -44 else -43))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,openTagTarget,Bool.false_eq_true,↓reduceIte,
    show (.ofNat 4 : Int64)=4 by rfl,Int64.sub_eq_add_neg,Int64.add_assoc,
    show (4+(2+Int64.ofInt (-44)) : Int64)= -Int64.ofNat 38 by decide,
    show (4+(2+Int64.ofInt (-43)) : Int64)= -Int64.ofNat 37 by decide] using h

/-- A live Lean string tag takes the actual retry-preparation branch. The
assertion path is unreachable and the complete RAM/register state survives. -/
theorem open_tag_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec (openTagBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openTagBytes large))
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1 = some 249)
    (cont : runsWith execute stop post fuel
      ⟨{ d with status := ⟨false,true,false,true,false,false⟩ },openTagTarget large pc⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (open_tag_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  rw [htag]
  simp only [Effects.All]
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (open_tag_fetch_4 large fsBase pc hc) ?_
  simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,
    BitVec.cpop_,BitVec.cpopNatRec_,BitVec.take,BitVec.signed,BitVec.toInt] using cont

end Mochi.Machine.Mmap
