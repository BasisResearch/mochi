import MochiMmap.MallocCode
import MochiMmap.AllocAbiCall
import MochiMmap.Stack

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def objectAllocArgsBytes (external : Bool) : List UInt8 :=
  [0xbf,if external then 24 else 16,0,0,0]

def externalAllocGuardBytes (large : Bool) : List UInt8 :=
  [0x48,0x89,0xc3,0x48,0x85,0xc0,0x0f,0x84,if large then 0x60 else 0x5f,1,0,0]

def ioAllocGuardBytes (large : Bool) : List UInt8 :=
  [0x48,0x85,0xc0,0x0f,0x84,if large then 0x28 else 0x2a,1,0,0]

def externalAllocGuardTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 364 else 363)

def ioAllocGuardTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 305 else 307)

theorem object_alloc_args_fetch (external : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (objectAllocArgsBytes external)) :
    fetchG fsBase mem pc=some ⟨5,plain .W32
      (.mov (reg .rdi .W32) (.imm (.int64 (if external then 24 else 16))))⟩ := by
  cases external <;> simpa only [fetchG,show Int64.ofNat 0=(0 : Int64) by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem object_alloc_args_loaded (execute : MachineState → Effects)
    (external : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes external)) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel
      ⟨{d with regs := {d.regs with rdi := if external then 24 else 16}},pc+5⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (object_alloc_args_fetch external fsBase pc hc) ?_
  cases external <;> simp only [Encoding.plain] <;> simp_mmap_at <;> exact cont

theorem external_alloc_guard_fetch_0 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (externalAllocGuardBytes large)) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.mov (reg .rbx .W64) (operand .rax .W64))⟩ := by
  cases large <;> simpa only [fetchG,show Int64.ofNat 0=(0 : Int64) by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem external_alloc_guard_fetch_3 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (externalAllocGuardBytes large)) :
    fetchG fsBase mem (pc+3)=some ⟨3,plain .W64 (.test (reg .rax .W64) (operand .rax .W64))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide) (by rfl)

theorem external_alloc_guard_fetch_6 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (externalAllocGuardBytes large)) :
    fetchG fsBase mem (pc+6)=some ⟨6,.branch (some .z) (externalAllocGuardTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 6 (by simp [externalAllocGuardBytes])
    (d := ⟨6,.branch (some .z) ((pc+.ofNat 6)+6+.ofNat (if large then 352 else 351))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,externalAllocGuardTarget,Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show Int64.ofNat 6=(6 : Int64) by rfl,
    show (6+(6+Int64.ofNat 352) : Int64)=Int64.ofNat 364 by decide,
    show (6+(6+Int64.ofNat 351) : Int64)=Int64.ofNat 363 by decide] using h

/-- The successful raw allocator's nonnull result reaches wrapping with its
complete pointer copied into RBX. Undefined AF remains universally quantified. -/
theorem external_alloc_guard_loaded (execute : MachineState → Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem pc.toBitVec (externalAllocGuardBytes large) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (externalAllocGuardBytes large))
    (hs : ∀ off : Nat, off ∈ [0,3,6] → pc+.ofNat off ≠ stop)
    (hnonnull : d.regs.rax.toBitVec ≠ 0#64)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{d with
        regs := {d.regs with rbx := d.regs.rax}
        status := StatusFlags.from_result d.regs.rax.toBitVec ⟨false,af,false⟩},pc+12⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (external_alloc_guard_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (external_alloc_guard_fetch_3 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 6 (by decide) hc) (hs 6 (by decide))
    (external_alloc_guard_fetch_6 large fsBase pc hc) ?_
  simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,hnonnull,Int64.add_assoc] using cont af

theorem io_alloc_guard_fetch_0 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (ioAllocGuardBytes large)) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.test (reg .rax .W64) (operand .rax .W64))⟩ := by
  cases large <;> simpa only [fetchG,show Int64.ofNat 0=(0 : Int64) by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem io_alloc_guard_fetch_3 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (ioAllocGuardBytes large)) :
    fetchG fsBase mem (pc+3)=some ⟨6,.branch (some .z) (ioAllocGuardTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by simp [ioAllocGuardBytes])
    (d := ⟨6,.branch (some .z) ((pc+.ofNat 3)+6+.ofNat (if large then 296 else 298))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,ioAllocGuardTarget,Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show Int64.ofNat 3=(3 : Int64) by rfl,
    show (3+(6+Int64.ofNat 296) : Int64)=Int64.ofNat 305 by decide,
    show (3+(6+Int64.ofNat 298) : Int64)=Int64.ofNat 307 by decide] using h

/-- The IO allocation's fetched guard reaches the result stores for every
nonnull allocator pointer while retaining all registers and RAM. -/
theorem io_alloc_guard_loaded (execute : MachineState → Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec (ioAllocGuardBytes large) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (ioAllocGuardBytes large))
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (hnonnull : d.regs.rax.toBitVec ≠ 0#64)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{d with status := StatusFlags.from_result d.regs.rax.toBitVec ⟨false,af,false⟩},pc+9⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (io_alloc_guard_fetch_0 large fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (io_alloc_guard_fetch_3 large fsBase pc hc) ?_
  simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,hnonnull,Int64.add_assoc] using cont af


def objectAllocArgsData (external : Bool) (d : MachineData) : MachineData :=
  {d with regs := {d.regs with rdi := if external then 24 else 16}}

/-- The fetched size move, actual CALL and successful runtime allocation
provide the existing aligned allocator result in three steps. -/
theorem object_alloc_call_loaded (execute : MachineState → Effects)
    (external : Bool) (fsBase : BitVec 64) (owned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData external d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData external d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData external d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData external d) (pc+5+5),entry⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes external))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData external d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData external d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (cont : ∀ t : MachineState, t.pc=pc+5+5 →
      AllocAbiReturn owned (nearCallData (objectAllocArgsData external d) (pc+5+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+2)+1) ⟨d,pc⟩
  apply object_alloc_args_loaded execute external fsBase d pc stop (fuel+2) post hargs hcArgs hsArgs
  exact alloc_abi_call_loaded execute owned available runtime (objectAllocArgsData external d)
    (pc+5) entry stop a b c z oldCallSlot fuel post hcall hruntime hcCall ht hsCall hsEntry
    hslot havailable halign hcontract cont

/-- The allocator frame and the proved CALL store compose to retain every
selected caller byte outside the pushed return address. -/
theorem AllocAbiReturn.nearCall_memory {owned : BitVec 64 → Prop}
    {d : MachineData} {t : MachineState} (returnPC : Int64)
    (h : AllocAbiReturn owned (nearCallData d returnPC) t)
    (hslot : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j) :
    ∀ p, owned p → t.data.dmem.get? p=d.dmem.get? p := by
  intro p hp
  exact (h.memory p hp).trans (nearCallData_memory owned d returnPC hslot p hp)


theorem AllocAbiReturn.nonnull_bits {owned : BitVec 64 → Prop}
    {d : MachineData} {t : MachineState} (h : AllocAbiReturn owned d t) :
    t.data.regs.rax.toBitVec ≠ 0#64 := by
  intro hz
  exact h.nonnull (UInt64.eq_of_toBitVec_eq hz)

/-- The actual guard consumes the existing allocator return. Its code bytes
follow from the CALL store frame and allocator memory preservation. -/
theorem external_alloc_guard_return (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (caller : MachineData) (t : MachineState) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hpc : t.pc=pc) (halloc : AllocAbiReturn owned (nearCallData caller pc) t)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem pc.toBitVec (externalAllocGuardBytes large) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt caller.dmem pc.toBitVec (externalAllocGuardBytes large))
    (hCodeOwned : ∀ i, i < (externalAllocGuardBytes large).length →
      owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hs : ∀ off : Nat, off ∈ [0,3,6] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{t.data with
        regs := {t.data.regs with rbx := t.data.regs.rax}
        status := StatusFlags.from_result t.data.regs.rax.toBitVec ⟨false,af,false⟩},pc+12⟩) :
    runsWith execute stop post (fuel+3) t := by
  have hFrame := halloc.nearCall_memory pc hStackSeparate
  have hBytes : BytesAt t.data.dmem pc.toBitVec (externalAllocGuardBytes large) :=
    bytesAt_frame hFrame hCodeOwned hc
  change runsWith execute stop post (fuel+3) ⟨t.data,t.pc⟩
  rw [hpc]
  exact external_alloc_guard_loaded execute large fsBase t.data pc stop fuel post
    hcode hBytes hs halloc.nonnull_bits cont

/-- The actual guard consumes the existing allocator return. Its code bytes
follow from the CALL store frame and allocator memory preservation. -/
theorem io_alloc_guard_return (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (caller : MachineData) (t : MachineState) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hpc : t.pc=pc) (halloc : AllocAbiReturn owned (nearCallData caller pc) t)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec (ioAllocGuardBytes large) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt caller.dmem pc.toBitVec (ioAllocGuardBytes large))
    (hCodeOwned : ∀ i, i < (ioAllocGuardBytes large).length →
      owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{t.data with status := StatusFlags.from_result t.data.regs.rax.toBitVec ⟨false,af,false⟩},pc+9⟩) :
    runsWith execute stop post (fuel+2) t := by
  have hFrame := halloc.nearCall_memory pc hStackSeparate
  have hBytes : BytesAt t.data.dmem pc.toBitVec (ioAllocGuardBytes large) :=
    bytesAt_frame hFrame hCodeOwned hc
  change runsWith execute stop post (fuel+2) ⟨t.data,t.pc⟩
  rw [hpc]
  exact io_alloc_guard_loaded execute large fsBase t.data pc stop fuel post
    hcode hBytes hs halloc.nonnull_bits cont

end Mochi.Machine.Mmap
