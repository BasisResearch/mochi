import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def mapHeaderEightBytes (large : Bool) : List UInt8 :=
  [0x41,0x83,0xfc,8,0x0f,0x82,if large then 0xed else 0xf5,0xfe,0xff,0xff]

def mapHeaderEightTarget (large : Bool) (pc : Int64) : Int64 :=
  pc-.ofNat (if large then 265 else 257)

theorem map_header_eight_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderEightBytes large)) :
    fetchG fsBase mem pc = some ⟨4,plain .W32 (.cmp (reg .r12 .W32) (.imm (.int64 8)))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_eight_fetch_4 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderEightBytes large)) :
    fetchG fsBase mem (pc+4) = some ⟨6,.branch (some .b) (mapHeaderEightTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by simp [mapHeaderEightBytes])
    (d := ⟨6,.branch (some .b) ((pc+.ofNat 4)+6+.ofInt (if large then -275 else -267))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,mapHeaderEightTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,show (.ofNat 4 : Int64)=4 by rfl,
    show (4+(6+Int64.ofInt (-267)) : Int64)= -Int64.ofNat 257 by decide,
    show (4+(6+Int64.ofInt (-275)) : Int64)= -Int64.ofNat 265 by decide] using h

/-- The actual unsigned comparison selects the last-word-only case or the
first-word loop using the full low count, with RAM and GPRs unchanged. -/
theorem map_header_eight_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec (mapHeaderEightBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderEightBytes large))
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (cont : ∀ status : StatusFlags, runsWith execute stop post fuel ⟨{ d with status := status },
      if (d.regs.r12.toBitVec.take 32).toNat < 8 then mapHeaderEightTarget large pc else pc+10⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_eight_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (map_header_eight_fetch_4 large fsBase pc hc) ?_
  simp_mmap_at
  let x := d.regs.r12.toBitVec.take 32
  let result := x-8#32
  let status := StatusFlags.from_result result
    ⟨result.unsigned != x.unsigned-(8#32).unsigned,
      (result.take 4).unsigned != (x.take 4).unsigned-((8#32).take 4).unsigned,
      result.signed != x.signed-(8#32).signed⟩
  by_cases h : (d.regs.r12.toBitVec.take 32).toNat < 8 <;>
    simpa [status,result,x,StatusFlags.from_result,Effects.All,h,Int64.add_assoc] using cont status

def mapHeaderFinishBytes : List UInt8 := [0x44,0x39,0xe2,0x72,0xed]

theorem map_header_finish_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderFinishBytes) :
    fetchG fsBase mem pc = some ⟨3,plain .W32 (.cmp (reg .rdx .W32) (operand .r12 .W32))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_finish_fetch_3 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mapHeaderFinishBytes) :
    fetchG fsBase mem (pc+3) = some ⟨2,.branch (some .b) (pc-14)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide)
    (d := ⟨2,.branch (some .b) ((pc+.ofNat 3)+2+(-19))⟩) (by rfl)
  simpa only [fetchG,Int64.sub_eq_add_neg,Int64.add_assoc,show (.ofNat 3 : Int64)=3 by rfl,
    show (3+(2+(-19)) : Int64)= -14 by decide] using h

/-- The real loop comparison finishes after the one first-word iteration
when its offset and aligned count have both reached eight. -/
theorem map_header_finish_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec mapHeaderFinishBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mapHeaderFinishBytes)
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (hdx : d.regs.rdx = 8) (h12 : d.regs.r12 = 8)
    (cont : runsWith execute stop post fuel
      ⟨{ d with status := ⟨false,true,false,true,false,false⟩ },pc+5⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_finish_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (map_header_finish_fetch_3 fsBase pc hc) ?_
  simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,hdx,h12,
    Reg64s.get_low_W32,Reg64s.get64,BitVec.take,BitVec.cpop_,BitVec.cpopNatRec_,
    BitVec.signed,BitVec.toInt,Int64.add_assoc] using cont

/-- Non-FS JMP bytes retain the exact earlier relocated scalar fetch. -/
theorem rel32_jump_fetchG (fsBase : BitVec 64) {mem : DataMem} (pc : Int64) (a b c z : UInt8)
    (hc : BytesAt mem pc.toBitVec [0xe9,a,b,c,z]) :
    fetchG fsBase mem pc = some ⟨5,.branch none (pc+5+rel32Offset a b c z)⟩ := by
  have hfirst : mem.get? pc.toBitVec = some 0xe9 := by simpa using hc 0 (by simp)
  rw [fetchG_non_fs fsBase mem pc (by rw [hfirst]; decide)]
  exact rel32_jump_fetchF pc a b c z hc

def mapHeaderDoneBytes (large : Bool) : List UInt8 :=
  [0xe9,if large then 0xcf else 0xd7,0xfe,0xff,0xff]

def mapHeaderDoneTarget (large : Bool) (pc : Int64) : Int64 :=
  pc-.ofNat (if large then 300 else 292)

theorem map_header_done_fetch (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderDoneBytes large)) :
    fetchG fsBase mem pc = some ⟨5,.branch none (mapHeaderDoneTarget large pc)⟩ := by
  have h := rel32_jump_fetchG fsBase pc (if large then 0xcf else 0xd7) 0xfe 0xff 0xff hc
  cases large <;> simpa only [mapHeaderDoneTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,
    show (5+rel32Offset 0xd7 0xfe 0xff 0xff : Int64)= -Int64.ofNat 292 by decide,
    show (5+rel32Offset 0xcf 0xfe 0xff 0xff : Int64)= -Int64.ofNat 300 by decide] using h

/-- The actual bulk-copy exit jumps to close with every data bit retained. -/
theorem map_header_done_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderDoneBytes large)) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨d,mapHeaderDoneTarget large pc⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (map_header_done_fetch large fsBase pc hc) ?_
  simpa only [instruction,Effects.All] using cont

end Mochi.Machine.Mmap
