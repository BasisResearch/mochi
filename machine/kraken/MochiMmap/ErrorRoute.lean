import MochiMmap.DecodeError
import MochiMmap.MapHeaderBranch

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def errorPathBytes : List UInt8 := [0x48,0x89,0xee]
def noMemoryArgsBytes : List UInt8 := [0x48,0x89,0xee,0xbf,12,0,0,0]
def openErrorJumpBytes : List UInt8 := [0xeb,0xa0]
def mmapErrorJumpBytes : List UInt8 := [0xe9,0x1d,0xff,0xff,0xff]
def noMemoryErrorJumpBytes : List UInt8 := [0xe9,0xe7,0xfe,0xff,0xff]

def noMemoryArgsData (d : MachineData) : MachineData :=
  {d with regs := {d.regs with rsi := d.regs.rbp, rdi := 12}}

theorem error_path_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec errorPathBytes) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.mov (reg .rsi .W64) (operand .rbp .W64))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem error_path_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec errorPathBytes) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨decodeErrorPathData d,pc+3⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (error_path_fetch fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  exact cont

theorem no_memory_args_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec noMemoryArgsBytes) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.mov (reg .rsi .W64) (operand .rbp .W64))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem no_memory_args_fetch_3 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec noMemoryArgsBytes) :
    fetchG fsBase mem (pc+3)=some ⟨5,plain .W32 (.mov (reg .rdi .W32) (.imm (.int64 12)))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide) (by rfl)

theorem no_memory_args_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec noMemoryArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec noMemoryArgsBytes)
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (cont : runsWith execute stop post fuel ⟨noMemoryArgsData d,pc+8⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by simpa using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (no_memory_args_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  change runsWith execute stop post (fuel+1) ⟨decodeErrorPathData d,pc+3⟩
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (no_memory_args_fetch_3 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simpa only [decodeErrorPathData,noMemoryArgsData,Int64.add_assoc,show (3+5 : Int64)=8 by decide] using cont

theorem no_memory_args_number (d : MachineData) : (noMemoryArgsData d).regs.rdi.toUInt32=12 := rfl

theorem open_error_jump_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec openErrorJumpBytes) :
    fetchG fsBase mem pc=some ⟨2,.branch none (pc-94)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide)
    (d := ⟨2,.branch none ((pc+.ofNat 0)+2+ -96)⟩) (by rfl)
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero,Int64.sub_eq_add_neg,
    Int64.add_assoc,show (2+ -96 : Int64)= -94 by decide] using h

theorem open_error_jump_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec openErrorJumpBytes) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨d,pc-94⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (open_error_jump_fetch fsBase pc hc) ?_
  simpa [instruction,Effects.All] using cont

/-- Every signed near-jump displacement is decoded and executed exactly. -/
theorem error_near_jump_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (a b c z : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe9,a,b,c,z]) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨d,pc+5+rel32Offset a b c z⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (rel32_jump_fetchG fsBase pc a b c z hc) ?_
  simpa [instruction,Effects.All] using cont

/-- The open failure carries its existing error number and complete path
through the fetched short jump to the common decoder CALL. -/
theorem open_error_route_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hpath : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hjump : execute ⟨decodeErrorPathData d,pc+3⟩=stepWith (fetchG fsBase) ⟨decodeErrorPathData d,pc+3⟩)
    (hcPath : BytesAt d.dmem pc.toBitVec errorPathBytes)
    (hcJump : BytesAt d.dmem (pc+3).toBitVec openErrorJumpBytes)
    (hsPath : pc ≠ stop) (hsJump : pc+3 ≠ stop)
    (cont : runsWith execute stop post fuel ⟨decodeErrorPathData d,(pc+3)-94⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  apply error_path_loaded execute fsBase d pc stop (fuel+1) post hpath hcPath hsPath
  exact open_error_jump_loaded execute fsBase (decodeErrorPathData d) (pc+3) stop fuel post
    hjump hcJump hsJump cont

/-- The mmap failure's two saved arguments reach the common decoder CALL
through their actual near jump with the original error number in EDI. -/
theorem mmap_error_route_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec decodeErrorArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hjump : execute ⟨decodeErrorArgsData d,pc+6⟩=stepWith (fetchG fsBase) ⟨decodeErrorArgsData d,pc+6⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes)
    (hcJump : BytesAt d.dmem (pc+6).toBitVec mmapErrorJumpBytes)
    (hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop) (hsJump : pc+6 ≠ stop)
    (cont : runsWith execute stop post fuel ⟨decodeErrorArgsData d,(pc+6)-222⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  apply decode_error_args_loaded execute fsBase d pc stop (fuel+1) post hargs hcArgs hsArgs
  apply error_near_jump_loaded execute fsBase (decodeErrorArgsData d) (pc+6) stop
    0x1d 0xff 0xff 0xff fuel post hjump hcJump hsJump
  simpa only [show rel32Offset 0x1d 0xff 0xff 0xff=(-227 : Int64) by decide,
    Int64.sub_eq_add_neg,Int64.add_assoc,show (5+ -227 : Int64)= -222 by decide] using cont

/-- The native malloc failure uses ENOMEM twelve and the saved path,
then takes its actual near jump to the common decoder CALL. -/
theorem no_memory_error_route_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec noMemoryArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hjump : execute ⟨noMemoryArgsData d,pc+8⟩=stepWith (fetchG fsBase) ⟨noMemoryArgsData d,pc+8⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec noMemoryArgsBytes)
    (hcJump : BytesAt d.dmem (pc+8).toBitVec noMemoryErrorJumpBytes)
    (hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop) (hsJump : pc+8 ≠ stop)
    (cont : runsWith execute stop post fuel ⟨noMemoryArgsData d,(pc+8)-276⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  apply no_memory_args_loaded execute fsBase d pc stop (fuel+1) post hargs hcArgs hsArgs
  apply error_near_jump_loaded execute fsBase (noMemoryArgsData d) (pc+8) stop
    0xe7 0xfe 0xff 0xff fuel post hjump hcJump hsJump
  simpa only [show rel32Offset 0xe7 0xfe 0xff 0xff=(-281 : Int64) by decide,
    Int64.sub_eq_add_neg,Int64.add_assoc,show (5+ -281 : Int64)= -276 by decide] using cont

end Mochi.Machine.Mmap
