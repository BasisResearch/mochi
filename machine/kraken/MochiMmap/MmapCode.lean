import MochiMmap.CanaryBase
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def mmapArgsBytes : List UInt8 :=
  [0x45,0x31,0xc9,0x31,0xff,0x41,0x89,0xd8,0xb9,1,0,0,0,0xba,1,0,0,0,0x4c,0x89,0xe6]

def mmapArgsData (d : MachineData) (af : Bool) : MachineData :=
  { d with
    regs := { d.regs with
      r9 := 0
      rdi := 0
      r8 := .ofBitVec ((d.regs.rbx.toBitVec.take 32).zeroExtend 64)
      rcx := 1
      rdx := 1
      rsi := d.regs.r12 }
    status := ⟨false,true,af,true,false,false⟩ }

def mmapResultBytes (large : Bool) : List UInt8 :=
  [0x48,0x83,0xf8,0xff,0x0f,0x84,if large then 0x8b else 0x85,1,0,0]

def mmapResultTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 405 else 399)

theorem mmap_args_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mmapArgsBytes) :
    fetchG fsBase mem pc = some ⟨3,plain .W32 (.xor (reg .r9 .W32) (operand .r9 .W32))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem mmap_args_fetch_3 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mmapArgsBytes) :
    fetchG fsBase mem (pc+3) = some ⟨2,plain .W32 (.xor (reg .rdi .W32) (operand .rdi .W32))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide) (by rfl)

theorem mmap_args_fetch_5 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mmapArgsBytes) :
    fetchG fsBase mem (pc+5) = some ⟨3,plain .W32 (.mov (reg .r8 .W32) (operand .rbx .W32))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 5 (by decide) (by rfl)

theorem mmap_args_fetch_8 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mmapArgsBytes) :
    fetchG fsBase mem (pc+8) = some ⟨5,plain .W32 (.mov (reg .rcx .W32) (.imm (.int64 1)))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 8 (by decide) (by rfl)

theorem mmap_args_fetch_13 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mmapArgsBytes) :
    fetchG fsBase mem (pc+13) = some ⟨5,plain .W32 (.mov (reg .rdx .W32) (.imm (.int64 1)))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 13 (by decide) (by rfl)

theorem mmap_args_fetch_18 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec mmapArgsBytes) :
    fetchG fsBase mem (pc+18) = some ⟨3,plain .W64 (.mov (reg .rsi .W64) (operand .r12 .W64))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 18 (by decide) (by rfl)

/-- Six fetched instructions pass NULL, exact length, PROT_READ, MAP_SHARED,
the complete low descriptor bits and zero offset to libc mmap. -/
theorem mmap_args_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,5,8,13,18] →
      BytesAt e.dmem pc.toBitVec mmapArgsBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mmapArgsBytes)
    (hs : ∀ off : Nat, off ∈ [0,3,5,8,13,18] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel ⟨mmapArgsData d af,pc+21⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (mmap_args_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af0
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide)) (mmap_args_fetch_3 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 5 (by decide) hc) (hs 5 (by decide)) (mmap_args_fetch_5 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 8 (by decide) hc) (hs 8 (by decide)) (mmap_args_fetch_8 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 13 (by decide) hc) (hs 13 (by decide)) (mmap_args_fetch_13 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 18 (by decide) hc) (hs 18 (by decide)) (mmap_args_fetch_18 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simpa [mmapArgsData,Reg64s.get_low_W32,Reg64s.get64,BitVec.cpop_,BitVec.cpopNatRec_,
    BitVec.take,BitVec.signed,BitVec.toInt] using cont af

theorem mmap_result_fetch_0 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mmapResultBytes large)) :
    fetchG fsBase mem pc = some ⟨4,plain .W64 (.cmp (reg .rax .W64) (.imm (.int64 (-1))))⟩ := by
  cases large <;> simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem mmap_result_fetch_4 (large : Bool) (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mmapResultBytes large)) :
    fetchG fsBase mem (pc+4) = some ⟨6,.branch (some .z) (mmapResultTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 4 (by simp [mmapResultBytes])
    (d := ⟨6,.branch (some .z) ((pc+.ofNat 4)+6+.ofNat (if large then 395 else 389))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,mmapResultTarget,Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show (.ofNat 4 : Int64)=4 by rfl,
    show (4+(6+Int64.ofNat 395) : Int64)=Int64.ofNat 405 by decide,
    show (4+(6+Int64.ofNat 389) : Int64)=Int64.ofNat 399 by decide] using h

/-- The real mmap comparison recognizes all bits of MAP_FAILED and
preserves the returned pointer, RAM, vectors and every GPR. -/
theorem mmap_result_loaded (execute : MachineState → Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec (mmapResultBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mmapResultBytes large))
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (cont : ∀ status : StatusFlags, status.zf = (d.regs.rax.toBitVec == 0xffffffffffffffff#64) →
      runsWith execute stop post fuel ⟨{ d with status := status },
        if d.regs.rax.toBitVec == 0xffffffffffffffff#64 then mmapResultTarget large pc else pc+10⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (mmap_result_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide))
    (mmap_result_fetch_4 large fsBase pc hc) ?_
  simp_mmap_at
  have hz : ((d.regs.rax.toBitVec-0xffffffffffffffff#64) == 0#64) =
      (d.regs.rax.toBitVec == 0xffffffffffffffff#64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,BitVec.sub_eq_iff_eq_add,BitVec.zero_add]
  let result := d.regs.rax.toBitVec-0xffffffffffffffff#64
  let status := StatusFlags.from_result result
    ⟨result.unsigned != d.regs.rax.toBitVec.unsigned-(0xffffffffffffffff#64).unsigned,
      (result.take 4).unsigned != (d.regs.rax.toBitVec.take 4).unsigned-((0xffffffffffffffff#64).take 4).unsigned,
      result.signed != d.regs.rax.toBitVec.signed-(0xffffffffffffffff#64).signed⟩
  have hstatus : status.zf = (d.regs.rax.toBitVec == 0xffffffffffffffff#64) := hz
  by_cases hp : d.regs.rax.toBitVec = 0xffffffffffffffff#64 <;>
    simpa [status,result,StatusFlags.from_result,Effects.All,hz,hp,Int64.add_assoc,
      BitVec.sub_eq_iff_eq_add,←UInt64.toNat_toBitVec] using cont status hstatus

end Mochi.Machine.Mmap
