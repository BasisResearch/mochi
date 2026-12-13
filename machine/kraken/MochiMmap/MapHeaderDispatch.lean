import MochiMmap.MapHeaderBranch

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def mapHeaderDispatchBytes (large : Bool) : List UInt8 :=
  [0x41,0x83,0xfc,8,0x0f,0x83,if large then 0x13 else 0x0d,1,0,0]

def mapHeaderDispatchTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 285 else 279)

theorem map_header_dispatch_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderDispatchBytes large)) :
    fetchG fsBase mem pc = some ⟨4,plain .W32 (.cmp (reg .r12 .W32) (.imm (.int64 8)))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_dispatch_fetch_4 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderDispatchBytes large)) :
    fetchG fsBase mem (pc+4) = some ⟨6,.branch (some .ae) (mapHeaderDispatchTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by simp [mapHeaderDispatchBytes])
    (d := ⟨6,.branch (some .ae) ((pc+.ofNat 4)+6+.ofInt (if large then 275 else 269))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,mapHeaderDispatchTarget,Bool.false_eq_true,↓reduceIte,
    Int64.add_assoc,show (.ofNat 4 : Int64)=4 by rfl,
    show (4+(6+Int64.ofInt 269) : Int64)= Int64.ofNat 279 by decide,
    show (4+(6+Int64.ofInt 275) : Int64)= Int64.ofNat 285 by decide] using h

theorem map_header_dispatch_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec (mapHeaderDispatchBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderDispatchBytes large))
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (cont : ∀ status : StatusFlags, runsWith execute stop post fuel ⟨{ d with status := status },
      if (d.regs.r12.toBitVec.take 32).toNat < 8 then pc+10 else mapHeaderDispatchTarget large pc⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_dispatch_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (map_header_dispatch_fetch_4 large fsBase pc hc) ?_
  simp_mmap_at
  let x := d.regs.r12.toBitVec.take 32
  let result := x-8#32
  let status := StatusFlags.from_result result
    ⟨result.unsigned != x.unsigned-(8#32).unsigned,
      (result.take 4).unsigned != (x.take 4).unsigned-((8#32).take 4).unsigned,
      result.signed != x.signed-(8#32).signed⟩
  by_cases h : (d.regs.r12.toBitVec.take 32).toNat < 8
  · have hge : ¬ 8 ≤ (d.regs.r12.toBitVec.take 32).toNat := by omega
    simpa [status,result,x,StatusFlags.from_result,Effects.All,h,hge,Int64.add_assoc] using cont status
  · have hge : 8 ≤ (d.regs.r12.toBitVec.take 32).toNat := by omega
    simpa [status,result,x,StatusFlags.from_result,Effects.All,h,hge,Int64.add_assoc] using cont status

def mapHeaderFourBytes (large : Bool) : List UInt8 :=
  [0x41,0xf6,0xc4,4,0x0f,0x85,if large then 0x89 else 0x83,1,0,0]

def mapHeaderFourTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 403 else 397)

theorem map_header_four_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderFourBytes large)) :
    fetchG fsBase mem pc = some ⟨4,plain .W8 (.test (reg .r12 .W8) (.imm (.int64 4)))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_four_fetch_4 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderFourBytes large)) :
    fetchG fsBase mem (pc+4) = some ⟨6,.branch (some .nz) (mapHeaderFourTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by simp [mapHeaderFourBytes])
    (d := ⟨6,.branch (some .nz) ((pc+.ofNat 4)+6+.ofInt (if large then 393 else 387))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,mapHeaderFourTarget,Bool.false_eq_true,↓reduceIte,
    Int64.add_assoc,show (.ofNat 4 : Int64)=4 by rfl,
    show (4+(6+Int64.ofInt 387) : Int64)= Int64.ofNat 397 by decide,
    show (4+(6+Int64.ofInt 393) : Int64)= Int64.ofNat 403 by decide] using h

theorem map_header_four_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec (mapHeaderFourBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderFourBytes large))
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (cont : ∀ status : StatusFlags, runsWith execute stop post fuel ⟨{ d with status := status },
      if (d.regs.r12.toBitVec.take 8 &&& 4#8)=0 then pc+10 else mapHeaderFourTarget large pc⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_four_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (map_header_four_fetch_4 large fsBase pc hc) ?_
  simp_mmap_at
  let result := d.regs.r12.toBitVec.take 8 &&& 4#8
  let status := StatusFlags.from_result result ⟨false,af,false⟩
  by_cases h : (d.regs.r12.toBitVec.take 8 &&& 4#8)=0#8 <;>
    simpa [Reg64s.get_low_W8,Reg64s.get64,result,status,StatusFlags.from_result,Effects.All,h,show (4#8).msb=false by decide,Int64.add_assoc] using cont status


def mapHeaderNonzeroBytes (large : Bool) : List UInt8 :=
  [0x45,0x85,0xe4,0x0f,0x85,if large then 0x39 else 0x33,1,0,0]

def mapHeaderNonzeroTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 322 else 316)

theorem map_header_nonzero_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderNonzeroBytes large)) :
    fetchG fsBase mem pc = some ⟨3,plain .W32 (.test (reg .r12 .W32) (operand .r12 .W32))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem map_header_nonzero_fetch_3 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderNonzeroBytes large)) :
    fetchG fsBase mem (pc+3) = some ⟨6,.branch (some .nz) (mapHeaderNonzeroTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by simp [mapHeaderNonzeroBytes])
    (d := ⟨6,.branch (some .nz) ((pc+.ofNat 3)+6+.ofInt (if large then 313 else 307))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,mapHeaderNonzeroTarget,Bool.false_eq_true,↓reduceIte,
    Int64.add_assoc,show (.ofNat 3 : Int64)=3 by rfl,
    show (3+(6+Int64.ofInt 307) : Int64)= Int64.ofNat 316 by decide,
    show (3+(6+Int64.ofInt 313) : Int64)= Int64.ofNat 322 by decide] using h

theorem map_header_nonzero_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec (mapHeaderNonzeroBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderNonzeroBytes large))
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (cont : ∀ status : StatusFlags, runsWith execute stop post fuel ⟨{ d with status := status },
      if (d.regs.r12.toBitVec.take 32)=0#32 then pc+9 else mapHeaderNonzeroTarget large pc⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (map_header_nonzero_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (map_header_nonzero_fetch_3 large fsBase pc hc) ?_
  simp_mmap_at
  let result := d.regs.r12.toBitVec.take 32
  let status := StatusFlags.from_result result ⟨false,af,false⟩
  by_cases h : d.regs.r12.toBitVec.take 32=0#32 <;>
    simpa [Reg64s.get_low_W32,Reg64s.get64,result,status,StatusFlags.from_result,Effects.All,h,
      show (0#32).msb=false by decide,Int64.add_assoc] using cont status

end Mochi.Machine.Mmap
