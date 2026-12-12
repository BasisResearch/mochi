import MochiMmap.OpenSavedStack
import MochiMmap.StoreWord
import MochiMmap.Lea

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

def openPrepareBytes (large : Bool) (a b c z : UInt8) : List UInt8 :=
  [0x64,0x48,0x8b,0x2c,0x25,0x28,0,0,0,
   0x48,0x89,0xac,0x24,(if large then 0xa8 else 0x98),0,0,0,
   0x48,0x89,0xfd,0x48,0x8d,0x3d,a,b,c,z]

theorem open_prepare_fetch_0 (large : Bool) (fsBase : BitVec 64) (a b c z : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openPrepareBytes large a b c z)) :
    fetchG fsBase mem (pc+.ofNat 0) = some ⟨9,Encoding.plain .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.mem (canaryAddress fsBase))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 0
    (by simp [openPrepareBytes]) (by rfl)

theorem open_prepare_fetch_9 (large : Bool) (fsBase : BitVec 64) (a b c z : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openPrepareBytes large a b c z)) :
    fetchG fsBase mem (pc+.ofNat 9) = some ⟨8,Encoding.plain .W64 (.mov (.mem ⟨some (.reg .rsp),none,.int64 (.ofNat (openFrameSize large-16))⟩) (.regOrMem (.reg (.low .rbp .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 9
    (by simp [openPrepareBytes]) (by rfl)

theorem open_prepare_fetch_17 (large : Bool) (fsBase : BitVec 64) (a b c z : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openPrepareBytes large a b c z)) :
    fetchG fsBase mem (pc+.ofNat 17) = some ⟨3,Encoding.plain .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rdi .W64))))⟩ := by
  cases large <;> exact fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 17
    (by simp [openPrepareBytes]) (by rfl)

theorem open_prepare_fetch_20 (large : Bool) (fsBase : BitVec 64) (a b c z : UInt8)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (openPrepareBytes large a b c z)) :
    fetchG fsBase mem (pc+20) = some ⟨7,Encoding.plain .W64 (.lea (.low .rdi .W64)
      ⟨some .rip,none,.int64 (rel32Offset a b c z)⟩)⟩ := by
  have hcLea := bytesAt_fragment pc.toBitVec (openPrepareBytes large a b c z)
    [0x48,0x8d,0x3d,a,b,c,z] 20 hc (by cases large <;> rfl) (by simp [openPrepareBytes])
  have hcLea' : BytesAt mem (pc+20).toBitVec [0x48,0x8d,0x3d,a,b,c,z] := by
    simpa only [Int64.toBitVec_add,show (20 : Int64).toBitVec=20#64 by rfl] using hcLea
  have hfirst : mem.get? (pc+20).toBitVec = some 0x48 := by simpa using hcLea' 0 (by simp)
  rw [fetchG_non_fs fsBase mem (pc+20) (by rw [hfirst]; decide)]
  exact rip_lea_rdi_fetch (pc+20) a b c z hcLea'

/-- The emitted full-width RBP store has the exact pinned RAM effect. -/
theorem mov64_rbp_all_ram (d : MachineData) (pc : Int64) (size : Nat)
    (address : AddrExpr) (target : BitVec 64) (old : Int) (post : MachineState → Prop)
    (haddress : @AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ address d.regs
      ⟨pc,pc+.ofNat size⟩ = target)
    (hslot : Mem.loadInt d.dmem target 8 = some old) :
    (instruction ⟨size,Encoding.plain .W64
      (.mov (.mem address) (.regOrMem (.reg (.low .rbp .W64))))⟩ ⟨d,pc⟩).All post =
      post ⟨{ d with dmem := Mem.storeInt d.dmem target 8 d.regs.rbp.toBitVec.toInt },pc+.ofNat size⟩ := by
  simp only [Encoding.plain,instruction,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    MachineData.set,MachineData.store,Reg64s.get_low_W64,Reg64s.get64,
    haddress,hslot,Effects.All,Width.bytes,BitVec.setWidth_eq]

def openPreparedData (large : Bool) (d : MachineData) (canary : UInt64)
    (onceEntry : Int64) : MachineData :=
  { d with
    regs := { d.regs with rbp := d.regs.rdi, rdi := .ofBitVec onceEntry.toBitVec }
    dmem := Mem.storeInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 canary.toBitVec.toInt }

/-- Four real instructions copy TLS to the stack, save the path in RBP and
pass the exact linked once-control pointer while retaining selected RAM. -/
theorem open_prepare_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc onceEntry stop : Int64)
    (canary : UInt64) (old : Int) (a b c z : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9,17,20] →
      BytesAt e.dmem pc.toBitVec (openPrepareBytes large a b c z) →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (openPrepareBytes large a b c z))
    (howned : ∀ i, i < 27 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hdis : ∀ p, owned p → ∀ j, j < 8 → p ≠
      d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 j)
    (htls : Mem.loadInt d.dmem (fsBase+40#64) 8 = some canary.toNat)
    (hslot : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 = some old)
    (htarget : onceEntry = pc+27+rel32Offset a b c z)
    (hs : ∀ off : Nat, off ∈ [0,9,17,20] → pc+.ofNat off ≠ stop)
    (cont : (∀ p, owned p → (openPreparedData large d canary onceEntry).dmem.get? p = d.dmem.get? p) →
      Mem.loadInt (openPreparedData large d canary onceEntry).dmem
        (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 = some canary.toNat →
      runsWith execute stop post fuel ⟨openPreparedData large d canary onceEntry,pc+27⟩) :
    runsWith execute stop post (fuel+4) ⟨d,pc⟩ := by
  let target := d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)
  let loaded : MachineData := { d with regs := { d.regs with rbp := canary } }
  let stored : MachineData := { loaded with dmem := Mem.storeInt d.dmem target 8 canary.toBitVec.toInt }
  have hbits : BitVec.ofInt 64 (canary.toNat : Int) = canary.toBitVec := by
    change BitVec.ofInt 64 (canary.toBitVec.toNat : Int) = canary.toBitVec
    simp only [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have hframe : ∀ p, owned p → stored.dmem.get? p = d.dmem.get? p := by
    intro p hp
    exact Mem.get?_storeInt_of_ne d.dmem target p 8 canary.toBitVec.toInt (hdis p hp)
  have hcStored : BytesAt stored.dmem pc.toBitVec (openPrepareBytes large a b c z) :=
    bytesAt_frame (bytes := openPrepareBytes large a b c z) hframe howned hc
  have hword : Mem.loadInt (openPreparedData large d canary onceEntry).dmem target 8 = some canary.toNat := by
    simpa only [openPreparedData,UInt64.toNat_toBitVec] using load_stored_u64 d.dmem target canary.toBitVec
  have hdisp : (Int64.ofNat (openFrameSize large-16)).toBitVec =
      BitVec.ofNat 64 (openFrameSize large-16) := by cases large <;> rfl
  have haddress : @AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      ⟨some (.reg .rsp),none,.int64 (.ofNat (openFrameSize large-16))⟩ loaded.regs
      ⟨pc+9,(pc+9)+.ofNat 8⟩ = target := by
    simp only [base_address,Reg64s.get64,hdisp]
    rfl
  have h0 : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (by simpa using open_prepare_fetch_0 large fsBase a b c z pc hc) ?_
  rw [canary_load_all fsBase d pc canary.toNat _ htls,hbits]
  simp only [MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  change runsWith execute stop post (fuel+3) ⟨loaded,pc+9⟩
  refine runsWith_step (hcode _ 9 (by decide) hc) (hs 9 (by decide))
    (open_prepare_fetch_9 large fsBase a b c z pc hc) ?_
  rw [mov64_rbp_all_ram loaded (pc+9) 8 _ target old _ haddress hslot]
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+2) ⟨stored,pc+17⟩
  refine runsWith_step (hcode _ 17 (by decide) hcStored) (hs 17 (by decide))
    (open_prepare_fetch_17 large fsBase a b c z pc hcStored) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  simp only [show (17+3 : Int64)=20 by decide]
  refine runsWith_step (hcode _ 20 (by decide) hcStored) (hs 20 (by decide))
    (open_prepare_fetch_20 large fsBase a b c z pc hcStored) ?_
  simp only [Encoding.plain]
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,show (.ofNat 7 : Int64)=7 by rfl,
    Int64.add_assoc pc 20 7,show (20+7 : Int64)=27 by decide]
  rw [←htarget]
  change runsWith execute stop post fuel ⟨openPreparedData large d canary onceEntry,pc+27⟩
  apply cont
  · exact hframe
  · exact hword

end Mochi.Machine.Mmap
