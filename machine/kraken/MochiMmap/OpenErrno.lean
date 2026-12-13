import MochiMmap.NearBranch
import MochiMmap.Fragments
import MochiMmap.U8At

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The errno load, comparison with EINTR and near error branch. -/
def openErrnoBytes (a b c z : UInt8) : List UInt8 :=
  [0x8b,0x38,0x83,0xff,0x04,0x0f,0x85,a,b,c,z]

theorem open_errno_fetch_0 (fsBase : BitVec 64) (a b c z : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openErrnoBytes a b c z)) :
    fetchG fsBase mem pc = some ⟨2,plain .W32
      (.mov (reg .rdi .W32) (.regOrMem (.mem (Mochi.Machine.Mmap.memory .rax 0))))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by simp [openErrnoBytes]) (by rfl)

theorem open_errno_fetch_2 (fsBase : BitVec 64) (a b c z : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openErrnoBytes a b c z)) :
    fetchG fsBase mem (pc+2) = some ⟨3,plain .W32
      (.cmp (reg .rdi .W32) (.imm (.int64 4)))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 2 (by simp [openErrnoBytes]) (by rfl)

theorem open_errno_fetch_5 (fsBase : BitVec 64) (a b c z : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openErrnoBytes a b c z)) :
    fetchG fsBase mem (pc+5) = some ⟨6,.branch (some .nz) (pc+11+rel32Offset a b c z)⟩ := by
  have hfragment := bytesAt_fragment pc.toBitVec (openErrnoBytes a b c z)
    [0x0f,0x85,a,b,c,z] 5 hc (by rfl) (by simp [openErrnoBytes])
  have hcNear : BytesAt mem (pc+5).toBitVec [0x0f,0x85,a,b,c,z] := by
    simpa only [Int64.toBitVec_add,show (5 : Int64).toBitVec=5#64 by rfl] using hfragment
  have h := rel32_nz_fetchG fsBase (pc+5) a b c z hcNear
  simpa only [Int64.add_assoc,show (5+6 : Int64)=11 by decide] using h

/-- The actual errno block preserves all RAM, vectors and remaining registers.
Only errno four re-enters the retry path. -/
theorem open_errno_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (a b c z : UInt8) (number : UInt32)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,5] →
      BytesAt e.dmem pc.toBitVec (openErrnoBytes a b c z) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openErrnoBytes a b c z))
    (hs : ∀ off : Nat, off ∈ [0,2,5] → pc+.ofNat off ≠ stop)
    (hword : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some number.toNat)
    (cont : ∀ status : StatusFlags, status.zf = (number.toBitVec == 4#32) →
      runsWith execute stop post fuel
        ⟨{ d with
          regs := { d.regs with rdi := .ofBitVec (number.toBitVec.zeroExtend 64) }
          status := status },
          if number.toBitVec == 4#32 then pc+11 else pc+11+rel32Offset a b c z⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  change Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some (number.toNat : Int) at hword
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (open_errno_fetch_0 fsBase a b c z pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [hword,Effects.All]
  have hbits : BitVec.ofInt 32 (number.toNat : Int) = number.toBitVec := by
    change BitVec.ofInt 32 (number.toBitVec.toNat : Int) = number.toBitVec
    simp only [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [hbits]
  refine runsWith_step (hcode _ 2 (by decide) hc) (hs 2 (by decide))
    (open_errno_fetch_2 fsBase a b c z pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 5 (by decide) hc) (hs 5 (by decide))
    (open_errno_fetch_5 fsBase a b c z pc hc) ?_
  simp_mmap_at
  have hz : ((number.toBitVec-4#32) == 0#32) = (number.toBitVec == 4#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,BitVec.sub_eq_iff_eq_add,BitVec.zero_add]
  let result := number.toBitVec-4#32
  let status := StatusFlags.from_result result
    ⟨result.unsigned != number.toBitVec.unsigned-(4#32).unsigned,
      (result.take 4).unsigned != (number.toBitVec.take 4).unsigned-((4#32).take 4).unsigned,
      result.signed != number.toBitVec.signed-(4#32).signed⟩
  have hstatus : status.zf = (number.toBitVec == 4#32) := hz
  by_cases hnumber : number.toBitVec = 4#32
  · have hvalue : number = 4 := UInt32.toBitVec_inj.mp hnumber
    subst number
    simpa [status,result,StatusFlags.from_result,Effects.All,Int64.add_assoc] using cont status hstatus
  · simpa [status,result,StatusFlags.from_result,Effects.All,hz,hnumber,
      BitVec.sub_eq_iff_eq_add,Int64.add_assoc,BitVec.zeroExtend_eq_setWidth] using cont status hstatus

end Mochi.Machine.Mmap
