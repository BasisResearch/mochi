import MochiMmap.CloseRuntime
import MochiMmap.OpenErrno

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def savedErrnoBytes : List UInt8 := [0x44,0x8b,0x20]

def savedErrnoData (d : MachineData) (number : UInt32) : MachineData :=
  {d with regs := {d.regs with r12 := .ofBitVec (number.toBitVec.zeroExtend 64)}}

theorem saved_errno_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec savedErrnoBytes) :
    fetchG fsBase mem pc=some ⟨3,plain .W32
      (.mov (reg .r12 .W32) (.regOrMem (.mem (Mochi.Machine.Mmap.memory .rax 0))))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem saved_errno_number (d : MachineData) (number : UInt32) :
    (savedErrnoData d number).regs.r12.toUInt32=number := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [savedErrnoData,UInt64.toBitVec_toUInt32,BitVec.take,hi]

/-- The error number is captured before close can change thread-local errno. -/
theorem saved_errno_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (number : UInt32) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec savedErrnoBytes) (hs : pc ≠ stop)
    (hword : Mem.loadInt d.dmem d.regs.rax.toBitVec 4=some (number.toNat : Int))
    (cont : runsWith execute stop post fuel ⟨savedErrnoData d number,pc+3⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (saved_errno_fetch fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [hword,Effects.All]
  have hbits : BitVec.ofInt 32 (number.toNat : Int)=number.toBitVec := by
    change BitVec.ofInt 32 (number.toBitVec.toNat : Int)=number.toBitVec
    simp only [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [hbits]
  exact cont

/-- The actual descriptor move, errno capture, CALL and libc return preserve
the original error in R12D even when close changes its own errno result. -/
theorem error_close_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (fd number : UInt32) (fsBase : BitVec 64) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hsave : execute ⟨closeArgsData d,pc+2⟩=stepWith (fetchG fsBase) ⟨closeArgsData d,pc+2⟩)
    (hcall : execute ⟨savedErrnoData (closeArgsData d) number,(pc+2)+3⟩=
      stepWith fetchF ⟨savedErrnoData (closeArgsData d) number,(pc+2)+3⟩)
    (hruntime : execute ⟨nearCallData (savedErrnoData (closeArgsData d) number) (((pc+2)+3)+5),entry⟩=
      runtime ⟨nearCallData (savedErrnoData (closeArgsData d) number) (((pc+2)+3)+5),entry⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec closeArgsBytes)
    (hcSave : BytesAt d.dmem (pc+2).toBitVec savedErrnoBytes)
    (hcCall : BytesAt d.dmem ((pc+2)+3).toBitVec [0xe8,a,b,c,z])
    (ht : entry=(((pc+2)+3)+5)+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsSave : pc+2 ≠ stop) (hsCall : (pc+2)+3 ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (hword : Mem.loadInt d.dmem d.regs.rax.toBitVec 4=some (number.toNat : Int))
    (havailable : available (nearCallData (savedErrnoData (closeArgsData d) number) (((pc+2)+3)+5)))
    (halign : (nearCallData (savedErrnoData (closeArgsData d) number) (((pc+2)+3)+5)).regs.rsp.toNat % 16=8)
    (hfd : d.regs.rbx.toUInt32=fd)
    (hcontract : LibcCloseContract owned available live fd entry runtime)
    (cont : ∀ t : MachineState, t.pc=(((pc+2)+3)+5) →
      LibcCloseReturn owned live
        (nearCallData (savedErrnoData (closeArgsData d) number) (((pc+2)+3)+5)) t →
      t.data.regs.r12.toUInt32=number → runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+4) ⟨d,pc⟩ := by
  apply close_args_loaded execute fsBase d pc stop (fuel+3) post hargs hcArgs hsArgs
  apply saved_errno_loaded execute fsBase (closeArgsData d) (pc+2) stop number (fuel+2) post
    hsave hcSave hsSave hword
  apply close_call_loaded execute owned available live fd runtime
    (savedErrnoData (closeArgsData d) number) ((pc+2)+3) entry stop a b c z oldCall fuel post
    hcall hruntime hcCall ht hsCall hsEntry hslot havailable halign
    ((close_args_fd d).trans hfd) hcontract
  intro t hpc hclose
  apply cont t hpc hclose
  rw [hclose.r12]
  exact saved_errno_number (closeArgsData d) number

end Mochi.Machine.Mmap
