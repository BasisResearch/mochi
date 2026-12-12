import MochiMmap.CanaryBase
import MochiMmap.OpenReturn
import MochiMmap.Fragments
import MochiMmap.Lea

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

def openSaveBytes (large : Bool) (a b c d : UInt8) : List UInt8 :=
  [0xf3,0x0f,0x1e,0xfa,0x41,0x55,0x48,0x8d,0x35,a,b,c,d,
   0x41,0x54,0x55,0x53,0x48,0x81,0xec,(if large then 0xb8 else 0xa8),0,0,0]

theorem open_save_fetch_0 (large : Bool) (fsBase : BitVec 64) (a b c d : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openSaveBytes large a b c d)) :
    fetchG fsBase mem (pc+.ofNat 0) = some ⟨4,.endbr64⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 0
    (by simp [openSaveBytes]) (by rfl)

theorem open_save_fetch_4 (large : Bool) (fsBase : BitVec 64) (a b c d : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openSaveBytes large a b c d)) :
    fetchG fsBase mem (pc+.ofNat 4) = some ⟨2,.instruction (.regular .W64 .W64 (.push (.reg (.low .r13 .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 4
    (by simp [openSaveBytes]) (by rfl)

theorem open_save_fetch_13 (large : Bool) (fsBase : BitVec 64) (a b c d : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openSaveBytes large a b c d)) :
    fetchG fsBase mem (pc+.ofNat 13) = some ⟨2,.instruction (.regular .W64 .W64 (.push (.reg (.low .r12 .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 13
    (by simp [openSaveBytes]) (by rfl)

theorem open_save_fetch_15 (large : Bool) (fsBase : BitVec 64) (a b c d : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openSaveBytes large a b c d)) :
    fetchG fsBase mem (pc+.ofNat 15) = some ⟨1,.instruction (.regular .W64 .W64 (.push (.reg (.low .rbp .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 15
    (by simp [openSaveBytes]) (by rfl)

theorem open_save_fetch_16 (large : Bool) (fsBase : BitVec 64) (a b c d : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openSaveBytes large a b c d)) :
    fetchG fsBase mem (pc+.ofNat 16) = some ⟨1,.instruction (.regular .W64 .W64 (.push (.reg (.low .rbx .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 16
    (by simp [openSaveBytes]) (by rfl)

theorem open_save_fetch_17 (large : Bool) (fsBase : BitVec 64) (a b c d : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openSaveBytes large a b c d)) :
    fetchG fsBase mem (pc+.ofNat 17) = some ⟨7,.instruction (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 (.ofNat (openFrameSize large))))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 17
    (by simp [openSaveBytes]) (by rfl)

theorem open_save_fetch_6 (large : Bool) (fsBase : BitVec 64) (a b c d : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openSaveBytes large a b c d)) :
    fetchG fsBase mem (pc+6) = some ⟨7,Encoding.plain .W64 (.lea (.low .rsi .W64)
      ⟨some .rip,none,.int64 (rel32Offset a b c d)⟩)⟩ := by
  have hcLea := bytesAt_fragment pc.toBitVec (openSaveBytes large a b c d)
    [0x48,0x8d,0x35,a,b,c,d] 6 hc (by cases large <;> rfl) (by cases large <;> simp [openSaveBytes])
  have hcLea' : BytesAt mem (pc+6).toBitVec [0x48,0x8d,0x35,a,b,c,d] := by
    simpa only [Int64.toBitVec_add,show (6 : Int64).toBitVec=6#64 by rfl] using hcLea
  have hfirst : mem.get? (pc+6).toBitVec = some 0x48 := by simpa using hcLea' 0 (by simp)
  rw [fetchG_non_fs fsBase mem (pc+6) (by rw [hfirst]; decide)]
  exact rip_lea_rsi_fetch (pc+6) a b c d hcLea'

/-- Machine snapshot after the four caller saves, linked init argument and
local-frame reservation. Arithmetic status is quantified by the block proof. -/
def openSavedData (large : Bool) (d : MachineData) (initEntry : Int64) : MachineData :=
  let d1 := pushedData d .r13
  let d2 := d1.setReg (.low .rsi .W64) initEntry.toBitVec
  let d3 := pushedData d2 .r12
  let d4 := pushedData d3 .rbp
  let d5 := pushedData d4 .rbx
  { d5 with regs := d5.regs.set64 .rsp (d5.regs.get64 .rsp-BitVec.ofNat 64 (openFrameSize large)) }

/-- Seven actual entry instructions save the caller and reserve the local
frame while retaining selected RAM outside the four saved-word slots. -/
theorem open_save_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc initEntry stop : Int64)
    (a b c z : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4,6,13,15,16,17] →
      BytesAt e.dmem pc.toBitVec (openSaveBytes large a b c z) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openSaveBytes large a b c z))
    (howned : ∀ i, i < 24 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hdis : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (htarget : initEntry = pc+13+rel32Offset a b c z)
    (hs : ∀ off : Nat, off ∈ [0,4,6,13,15,16,17] → pc+.ofNat off ≠ stop)
    (w8 w16 w24 w32 : Int)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (cont : ∀ e : MachineData, e.regs = (openSavedData large d initEntry).regs →
      e.dmem = (openSavedData large d initEntry).dmem → e.zmms = d.zmms →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,pc+24⟩) :
    runsWith execute stop post (fuel+7) ⟨d,pc⟩ := by
  let d1 := pushedData d .r13
  let d2 := d1.setReg (.low .rsi .W64) initEntry.toBitVec
  let d3 := pushedData d2 .r12
  let d4 := pushedData d3 .rbp
  let d5 := pushedData d4 .rbx
  have hs2 : Mem.loadInt d2.dmem (d2.regs.rsp.toBitVec-8#64) 8 = some w16 := by
    simpa [d1,d2,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,BitVec.sub_sub] using
      (pushedData_lower_slot d .r13 16 (by decide) (by decide)).trans h16
  have hs3 : Mem.loadInt d3.dmem (d3.regs.rsp.toBitVec-8#64) 8 = some w24 := by
    have h1 := (pushedData_lower_slot d .r13 24 (by decide) (by decide)).trans h24
    have h2 := pushedData_lower_slot d2 .r12 16 (by decide) (by decide)
    simp [d1,d2,d3,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,BitVec.sub_sub] at h1 h2 ⊢
    exact h2.trans h1
  have hs4 : Mem.loadInt d4.dmem (d4.regs.rsp.toBitVec-8#64) 8 = some w32 := by
    have h1 := (pushedData_lower_slot d .r13 32 (by decide) (by decide)).trans h32
    have h2 := pushedData_lower_slot d2 .r12 24 (by decide) (by decide)
    have h3 := pushedData_lower_slot d3 .rbp 16 (by decide) (by decide)
    simp [d1,d2,d3,d4,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,BitVec.sub_sub] at h1 h2 h3 ⊢
    exact h3.trans (h2.trans h1)
  have hf1 := pushedData_protected owned d .r13 (hdis 8 (by decide))
  have hd2 : ∀ p, owned p → ∀ j, j < 8 → p ≠ d2.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa [d1,d2,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,BitVec.sub_sub] using hdis 16 (by decide)
  have hf2 := pushedData_protected owned d2 .r12 hd2
  have hd3 : ∀ p, owned p → ∀ j, j < 8 → p ≠ d3.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa [d1,d2,d3,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,BitVec.sub_sub] using hdis 24 (by decide)
  have hf3 := pushedData_protected owned d3 .rbp hd3
  have hd4 : ∀ p, owned p → ∀ j, j < 8 → p ≠ d4.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa [d1,d2,d3,d4,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,BitVec.sub_sub] using hdis 32 (by decide)
  have hf4 := pushedData_protected owned d4 .rbx hd4
  have hc1 := bytesAt_frame (bytes := openSaveBytes large a b c z) hf1 howned hc
  have hc2 : BytesAt d2.dmem pc.toBitVec (openSaveBytes large a b c z) := hc1
  have hc3 := bytesAt_frame (bytes := openSaveBytes large a b c z) hf2 howned hc2
  have hc4 := bytesAt_frame (bytes := openSaveBytes large a b c z) hf3 howned hc3
  have hc5 := bytesAt_frame (bytes := openSaveBytes large a b c z) hf4 howned hc4
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (by simpa using open_save_fetch_0 large fsBase a b c z pc hc) ?_
  simp_mmap_at
  apply push_continue execute (fetchG fsBase) d (pc+4) stop 2 (fuel+5) .r13 w8 post
    (hcode d 4 (by decide) hc) (hs 4 (by decide))
    (open_save_fetch_4 large fsBase a b c z pc hc) h8
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+5) ⟨d1,pc+6⟩
  refine runsWith_step (hcode _ 6 (by decide) hc1) (hs 6 (by decide))
    (open_save_fetch_6 large fsBase a b c z pc hc1) ?_
  simp only [Encoding.plain]
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,show (.ofNat 7 : Int64)=7 by rfl,
    Int64.add_assoc pc 6 7,show (6+7 : Int64)=13 by decide]
  rw [←htarget]
  change runsWith execute stop post (fuel+4) ⟨d2,pc+13⟩
  apply push_continue execute (fetchG fsBase) d2 (pc+13) stop 2 (fuel+3) .r12 w16 post
    (hcode d2 13 (by decide) hc2) (hs 13 (by decide))
    (open_save_fetch_13 large fsBase a b c z pc hc2) hs2
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+3) ⟨d3,pc+15⟩
  apply push_continue execute (fetchG fsBase) d3 (pc+15) stop 1 (fuel+2) .rbp w24 post
    (hcode d3 15 (by decide) hc3) (hs 15 (by decide))
    (open_save_fetch_15 large fsBase a b c z pc hc3) hs3
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+2) ⟨d4,pc+16⟩
  apply push_continue execute (fetchG fsBase) d4 (pc+16) stop 1 (fuel+1) .rbx w32 post
    (hcode d4 16 (by decide) hc4) (hs 16 (by decide))
    (open_save_fetch_16 large fsBase a b c z pc hc4) hs4
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+1) ⟨d5,pc+17⟩
  refine runsWith_step (hcode _ 17 (by decide) hc5) (hs 17 (by decide))
    (open_save_fetch_17 large fsBase a b c z pc hc5) ?_
  simp_mmap_at
  change runsWith execute stop post fuel ⟨_,pc+24⟩
  apply cont
  · rfl
  · rfl
  · rfl
  · intro p hp
    exact (hf4 p hp).trans ((hf3 p hp).trans ((hf2 p hp).trans (hf1 p hp)))

end Mochi.Machine.Mmap
