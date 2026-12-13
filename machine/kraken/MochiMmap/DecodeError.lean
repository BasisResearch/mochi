import MochiMmap.CloseRuntime
import MochiMmap.ErrorAlloc

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- A standard Lean-runtime error value with its caller frame and live
resources. The supplied representation relates the full result word to the
actual int error number and borrowed path passed to the runtime. -/
structure DecodeErrorReturn (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (d : MachineData) (t : MachineState) : Prop
    extends ByteReturn owned d t.data.regs.rax.toUInt8 t where
  decoded : rep t.data.dmem t.data.regs.rax number path
  live : live t.data

/-- The Lean-runtime decoder returns finitely through the System V ABI.
Availability includes valid borrowed path resources and successful standard
runtime allocation. Its error-value representation is an explicit FFI input. -/
def DecodeErrorContract (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop)
    (number : UInt32) (path : UInt64) (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int), available d →
    d.regs.rsp.toNat % 16=8 → d.regs.rdi.toUInt32=number → d.regs.rsi=path →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some word →
    BitVec.ofInt 64 word=ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc=ret ∧
      DecodeErrorReturn owned live rep number path d t)

theorem decode_error_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+rel32Offset a b c z) (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (hnumber : d.regs.rdi.toUInt32=number) (hpath : d.regs.rsi=path)
    (hcontract : DecodeErrorContract owned available live rep number path entry runtime)
    (cont : ∀ t : MachineState, t.pc=pc+5 →
      DecodeErrorReturn owned live rep number path (nearCallData d (pc+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c z oldCall (fuel+1) post
    hcode hc ht hsCall hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturn⟩ := nearCallData_returnPC d (pc+5)
  apply effects_all_mono _ _ _ ?_
    (hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign hnumber hpath hword hreturn)
  intro t htResult
  exact cont t htResult.1 htResult.2

def decodeErrorArgsBytes : List UInt8 := [0x48,0x89,0xee,0x44,0x89,0xe7]

def decodeErrorPathData (d : MachineData) : MachineData :=
  {d with regs := {d.regs with rsi := d.regs.rbp}}

def decodeErrorArgsData (d : MachineData) : MachineData :=
  {d with
    regs := {d.regs with
      rsi := d.regs.rbp
      rdi := .ofBitVec ((d.regs.r12.toBitVec.take 32).zeroExtend 64)}}

theorem decode_error_args_fetch_0 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec decodeErrorArgsBytes) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.mov (reg .rsi .W64) (operand .rbp .W64))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem decode_error_args_fetch_3 (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec decodeErrorArgsBytes) :
    fetchG fsBase mem (pc+3)=some ⟨3,plain .W32 (.mov (reg .rdi .W32) (operand .r12 .W32))⟩ := by
  exact fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide) (by rfl)

theorem decode_error_args_number (d : MachineData) :
    (decodeErrorArgsData d).regs.rdi.toUInt32=d.regs.r12.toUInt32 := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [decodeErrorArgsData,UInt64.toBitVec_toUInt32,BitVec.take,hi]

theorem decode_error_args_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec decodeErrorArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes)
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (cont : runsWith execute stop post fuel ⟨decodeErrorArgsData d,pc+6⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by simpa using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (decode_error_args_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  change runsWith execute stop post (fuel+1) ⟨decodeErrorPathData d,pc+3⟩
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (decode_error_args_fetch_3 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simpa only [decodeErrorPathData,decodeErrorArgsData,Int64.add_assoc,show (3+3 : Int64)=6 by decide] using cont

/-- Both actual argument moves, the fetched CALL and finite standard decoder
compose with the complete saved path and exact low int error number. -/
theorem decode_error_prepared_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (fsBase : BitVec 64) (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec decodeErrorArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcall : execute ⟨decodeErrorArgsData d,pc+6⟩=stepWith fetchF ⟨decodeErrorArgsData d,pc+6⟩)
    (hruntime : execute ⟨nearCallData (decodeErrorArgsData d) ((pc+6)+5),entry⟩=
      runtime ⟨nearCallData (decodeErrorArgsData d) ((pc+6)+5),entry⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes)
    (hcCall : BytesAt d.dmem (pc+6).toBitVec [0xe8,a,b,c,z])
    (ht : entry=(pc+6)+5+rel32Offset a b c z)
    (hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (hsCall : pc+6 ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData (decodeErrorArgsData d) ((pc+6)+5)))
    (halign : (nearCallData (decodeErrorArgsData d) ((pc+6)+5)).regs.rsp.toNat % 16=8)
    (hnumber : d.regs.r12.toUInt32=number) (hpath : d.regs.rbp=path)
    (hcontract : DecodeErrorContract owned available live rep number path entry runtime)
    (cont : ∀ t : MachineState, t.pc=(pc+6)+5 →
      DecodeErrorReturn owned live rep number path (nearCallData (decodeErrorArgsData d) ((pc+6)+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+4) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+2)+2) ⟨d,pc⟩
  apply decode_error_args_loaded execute fsBase d pc stop (fuel+2) post hargs hcArgs hsArgs
  exact decode_error_call_loaded execute owned available live rep number path runtime (decodeErrorArgsData d)
    (pc+6) entry stop a b c z oldCall fuel post hcall hruntime hcCall ht hsCall hsEntry hslot
    havailable halign ((decode_error_args_number d).trans hnumber) hpath hcontract cont

/-- The prepared decoder return retains the exact saved registers, full
caller stack, selected RAM and error-number/path interpretation. -/
theorem DecodeErrorReturn.prepared_frame (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (d : MachineData) (ret : Int64) (t : MachineState)
    (h : DecodeErrorReturn owned live rep number path (nearCallData (decodeErrorArgsData d) ret) t)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned d t.data ∧ t.data.regs.rbx=d.regs.rbx ∧
      rep t.data.dmem t.data.regs.rax number path ∧ live t.data := by
  have hf := ByteReturn.nearLoopFrame owned (decodeErrorArgsData d) ret _ t h.toByteReturn hseparate
  exact ⟨⟨hf.memory,hf.stack,hf.path,hf.r12,hf.r13,hf.r14,hf.r15⟩,h.rbx,h.decoded,h.live⟩


/-- The prepared decoder CALL and fetched full-word publication retain the
error interpretation and selected caller resources in five steps. -/
theorem decode_error_published_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (fsBase : BitVec 64) (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec decodeErrorArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcall : execute ⟨decodeErrorArgsData d,pc+6⟩=stepWith fetchF ⟨decodeErrorArgsData d,pc+6⟩)
    (hruntime : execute ⟨nearCallData (decodeErrorArgsData d) ((pc+6)+5),entry⟩=
      runtime ⟨nearCallData (decodeErrorArgsData d) ((pc+6)+5),entry⟩)
    (hmove : ∀ e : MachineData, BytesAt e.dmem ((pc+6)+5).toBitVec errorObjectMoveBytes →
      execute ⟨e,(pc+6)+5⟩=stepWith (fetchG fsBase) ⟨e,(pc+6)+5⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes)
    (hcCall : BytesAt d.dmem (pc+6).toBitVec [0xe8,a,b,c,z])
    (hcMove : BytesAt d.dmem ((pc+6)+5).toBitVec errorObjectMoveBytes)
    (hMoveOwned : ∀ i, i < errorObjectMoveBytes.length →
      owned (((pc+6)+5).toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (ht : entry=(pc+6)+5+rel32Offset a b c z)
    (hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (hsCall : pc+6 ≠ stop) (hsEntry : entry ≠ stop) (hsMove : (pc+6)+5 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData (decodeErrorArgsData d) ((pc+6)+5)))
    (halign : (nearCallData (decodeErrorArgsData d) ((pc+6)+5)).regs.rsp.toNat % 16=8)
    (hnumber : d.regs.r12.toUInt32=number) (hpath : d.regs.rbp=path)
    (hcontract : DecodeErrorContract owned available live rep number path entry runtime)
    (cont : ∀ t : MachineState, t.pc=(pc+6)+5 →
      DecodeErrorReturn owned live rep number path (nearCallData (decodeErrorArgsData d) ((pc+6)+5)) t →
      let next := {t.data with regs := {t.data.regs with rbx := t.data.regs.rax}}
      OpenLoopFrame owned d next → rep next.dmem next.regs.rbx number path → live t.data →
      runsWith execute stop post fuel ⟨next,pc+14⟩) :
    runsWith execute stop post (fuel+5) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+1)+4) ⟨d,pc⟩
  apply decode_error_prepared_call_loaded execute owned available live rep number path fsBase runtime
    d pc entry stop a b c z oldCall (fuel+1) post hargs hcall hruntime hcArgs hcCall ht hsArgs
    hsCall hsEntry hslot havailable halign hnumber hpath hcontract
  intro t hpc hdecode
  obtain ⟨hf,hbx,hrep,hlive⟩ := hdecode.prepared_frame owned live rep number path d ((pc+6)+5) t hSeparate
  have hc : BytesAt t.data.dmem ((pc+6)+5).toBitVec errorObjectMoveBytes :=
    bytesAt_frame hf.memory hMoveOwned hcMove
  change runsWith execute stop post (fuel+1) ⟨t.data,t.pc⟩
  rw [hpc]
  apply error_object_move_loaded execute fsBase t.data ((pc+6)+5) stop fuel post
    (hmove t.data hc) hc hsMove
  have hframe : OpenLoopFrame owned d {t.data with regs := {t.data.regs with rbx := t.data.regs.rax}} :=
    ⟨hf.memory,hf.stack,hf.path,hf.r12,hf.r13,hf.r14,hf.r15⟩
  simpa only [Int64.add_assoc,show (6+(5+3) : Int64)=14 by decide] using
    cont t hpc hdecode hframe hrep hlive

end Mochi.Machine.Mmap
