import MochiMmap.Canary
import MochiMmap.Stack
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

def openFrameSize (large : Bool) : Nat := if large then 184 else 168

def openReturnBytes (large : Bool) : List UInt8 :=
  [0x48,0x81,0xc4,(if large then 0xb8 else 0xa8),0,0,0,
   0x5b,0x5d,0x41,0x5c,0x41,0x5d,0xc3]

theorem open_return_fetch_0 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openReturnBytes large)) :
    fetchG fsBase mem (pc+.ofNat 0) = some ⟨7,.instruction (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 (.ofNat (openFrameSize large))))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 0
    (by decide) (by rfl)

theorem open_return_fetch_7 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openReturnBytes large)) :
    fetchG fsBase mem (pc+.ofNat 7) = some ⟨1,.instruction (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 7
    (by decide) (by rfl)

theorem open_return_fetch_8 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openReturnBytes large)) :
    fetchG fsBase mem (pc+.ofNat 8) = some ⟨1,.instruction (.regular .W64 .W64 (.pop (.reg (.low .rbp .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 8
    (by decide) (by rfl)

theorem open_return_fetch_9 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openReturnBytes large)) :
    fetchG fsBase mem (pc+.ofNat 9) = some ⟨2,.instruction (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 9
    (by decide) (by rfl)

theorem open_return_fetch_11 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openReturnBytes large)) :
    fetchG fsBase mem (pc+.ofNat 11) = some ⟨2,.instruction (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 11
    (by decide) (by rfl)

theorem open_return_fetch_13 (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openReturnBytes large)) :
    fetchG fsBase mem (pc+.ofNat 13) = some ⟨1,.instruction (.regular .W64 .W64 .ret)⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 13
    (by decide) (by rfl)

/-- Saved System V words above the constructor's local frame. -/
structure OpenReturnStack (large : Bool) (d caller : MachineData) (stop : Int64) : Prop where
  rbx : ∃ word : Int, Mem.loadInt d.dmem
    (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.rbx.toBitVec
  rbp : ∃ word : Int, Mem.loadInt d.dmem
    (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+8#64) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.rbp.toBitVec
  r12 : ∃ word : Int, Mem.loadInt d.dmem
    (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+16#64) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.r12.toBitVec
  r13 : ∃ word : Int, Mem.loadInt d.dmem
    (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+24#64) 8 = some word ∧
    BitVec.ofInt 64 word = caller.regs.r13.toBitVec
  returnPC : ∃ word : Int, Mem.loadInt d.dmem
    (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+32#64) 8 = some word ∧
    BitVec.ofInt 64 word = stop.toBitVec
  stack : d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+32#64 = caller.regs.rsp.toBitVec
  r14 : d.regs.r14 = caller.regs.r14
  r15 : d.regs.r15 = caller.regs.r15

theorem open_return_loaded (execute : MachineState → Effects) (large : Bool)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem pc.toBitVec (openReturnBytes large) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openReturnBytes large))
    (hs : ∀ off : Nat, off ∈ [0,7,8,9,11,13] → pc+.ofNat off ≠ stop)
    (hstack : OpenReturnStack large d caller stop) :
    runsWith execute stop
      (U8Result { caller with dmem := d.dmem,zmms := d.zmms } d.regs.rax)
      6 ⟨d,pc⟩ := by
  obtain ⟨vb,hb,hvb⟩ := hstack.rbx
  obtain ⟨vp,hp,hvp⟩ := hstack.rbp
  obtain ⟨v12,h12,hv12⟩ := hstack.r12
  obtain ⟨v13,h13,hv13⟩ := hstack.r13
  obtain ⟨vr,hr,hvr⟩ := hstack.returnPC
  have hb' : Mem.loadInt d.dmem
      (BitVec.ofNat 64 (openFrameSize large)+d.regs.rsp.toBitVec) 8 = some vb := by
    simpa only [BitVec.add_comm] using hb
  have hp' : Mem.loadInt d.dmem
      (BitVec.ofNat 64 (openFrameSize large)+d.regs.rsp.toBitVec+8#64) 8 = some vp := by
    rw [BitVec.add_comm (BitVec.ofNat 64 (openFrameSize large)) d.regs.rsp.toBitVec]
    exact hp
  have h12' : Mem.loadInt d.dmem
      (BitVec.ofNat 64 (openFrameSize large)+d.regs.rsp.toBitVec+16#64) 8 = some v12 := by
    rw [BitVec.add_comm (BitVec.ofNat 64 (openFrameSize large)) d.regs.rsp.toBitVec]
    exact h12
  have h13' : Mem.loadInt d.dmem
      (BitVec.ofNat 64 (openFrameSize large)+d.regs.rsp.toBitVec+24#64) 8 = some v13 := by
    rw [BitVec.add_comm (BitVec.ofNat 64 (openFrameSize large)) d.regs.rsp.toBitVec]
    exact h13
  have hr' : Mem.loadInt d.dmem
      (BitVec.ofNat 64 (openFrameSize large)+d.regs.rsp.toBitVec+32#64) 8 = some vr := by
    rw [BitVec.add_comm (BitVec.ofNat 64 (openFrameSize large)) d.regs.rsp.toBitVec]
    exact hr
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  simp only [BitVec.add_assoc] at hp' h12' h13' hr'
  refine runsWith_step h0 hs0 (by simpa using open_return_fetch_0 _ fsBase pc hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 7 (by decide) hc) (hs 7 (by decide))
    (open_return_fetch_7 _ fsBase pc hc) ?_
  simp_mmap_at
  simp only [hb',Effects.All]
  refine runsWith_step (hcode _ 8 (by decide) hc) (hs 8 (by decide))
    (open_return_fetch_8 _ fsBase pc hc) ?_
  simp_mmap_at
  simp only [BitVec.add_assoc,hp',Effects.All]
  refine runsWith_step (hcode _ 9 (by decide) hc) (hs 9 (by decide))
    (open_return_fetch_9 _ fsBase pc hc) ?_
  simp_mmap_at
  simp only [BitVec.add_assoc,show (8#64+8#64)=16#64 by decide,h12',Effects.All]
  refine runsWith_step (hcode _ 11 (by decide) hc) (hs 11 (by decide))
    (open_return_fetch_11 _ fsBase pc hc) ?_
  simp_mmap_at
  simp only [BitVec.add_assoc,show (8#64+(8#64+8#64))=24#64 by decide,h13',Effects.All]
  refine runsWith_step (hcode _ 13 (by decide) hc) (hs 13 (by decide))
    (open_return_fetch_13 _ fsBase pc hc) ?_
  simp_mmap_at
  simp only [BitVec.add_assoc,show (8#64+(8#64+(8#64+8#64)))=32#64 by decide,hr',Effects.All]
  have hvret : Int64.ofInt vr = stop := by
    apply Int64.toBitVec_inj.mp
    simpa only [Int64.toBitVec_ofInt] using hvr
  rw [hvret]
  simp only [runsWith,↓reduceIte,U8Result]
  refine ⟨True.intro,True.intro,True.intro,?_,?_,?_,?_,?_,hstack.r14,hstack.r15⟩
  · simp only [UInt64.toBitVec_add,UInt64.toBitVec_ofNat]
    have hcaller : BitVec.ofNat 64 (openFrameSize large)+(d.regs.rsp.toBitVec+32#64) =
        caller.regs.rsp.toBitVec := by
      rw [←BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (openFrameSize large)) d.regs.rsp.toBitVec]
      exact hstack.stack
    rw [←hcaller]
    simp only [BitVec.add_assoc]
    rfl
  · apply UInt64.toBitVec_inj.mp
    exact hvb
  · apply UInt64.toBitVec_inj.mp
    exact hvp
  · apply UInt64.toBitVec_inj.mp
    exact hv12
  · apply UInt64.toBitVec_inj.mp
    exact hv13

end Mochi.Machine.Mmap
