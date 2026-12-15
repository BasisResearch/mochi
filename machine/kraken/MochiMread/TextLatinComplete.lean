import MochiMread.TextLatinReturnCursor

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def TextLatinCompleteResult (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (savedRbx savedRbp : UInt64) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.output.stderr=initial.stderr ∧
    ∃ remaining : ByteArray,
      TextLatinCursor owned
        {caller with regs := {caller.regs with
          rsp := caller.regs.rsp+16+8+8+8,rbx := savedRbx,rbp := savedRbp}}
        base origin bytes bytes.size remaining final ∧
      final.world.output.stdout.toList ++ remaining.toList=
        (initial.stdout.toList ++ pending.toList) ++ (Mochi.Disk.R2.Read.latin1 bytes).toList) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ rest : List UInt8, final.world.output.stdout.toList ++ rest=
      (initial.stdout.toList ++ pending.toList) ++ (Mochi.Disk.R2.Read.latin1 bytes).toList)

/-- The streaming body and original epilogue retain the old decoder result and restore the caller's stored save words. -/
theorem text_latin_complete_world (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (savedRbx savedRbp : UInt64)
    (resources : TextLatinStreamResources owned caller base origin bytes)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536)
    (stackOwned : ∀ offset : Nat, offset∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] → base+Int64.ofNat offset≠stop) :
    Eventually textMachine
      (TextLatinCompleteResult owned caller base stop origin bytes initial pending savedRbx savedRbp)
      ⟨⟨caller,base+216⟩,⟨initial,none⟩⟩ := by
  have body := text_latin_body_world owned caller base origin bytes initial pending resources positive
    sourceRegister endingRegister bufferRegister descriptor pendingAt countWord slots bound
  apply eventually_trans textMachine _ _ _ body
  intro intermediate result
  rcases result with success | failed
  · rcases intermediate with ⟨⟨current,pc⟩,world⟩
    obtain ⟨position,stderr,⟨remaining,cursor,stdout⟩⟩ := success
    change pc=base+267 at position
    subst pc
    have code := cursor.currentCode resources
    have returned := text_latin_return_cursor_world owned caller current base stop origin bytes remaining world
      savedRbx savedRbp cursor code stackOwned rbxWord rbpWord returnWord outside
    apply eventually_weaken textMachine _ _ _ ?_ returned
    rintro final ⟨position,finalCursor,sameWorld⟩
    apply Or.inl
    refine ⟨position,?_,⟨remaining,finalCursor,?_⟩⟩
    · rw [sameWorld]
      exact stderr
    · rw [sameWorld]
      exact stdout
  · exact Eventually.done intermediate (Or.inr failed)

theorem text_latin_complete_safe (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (savedRbx savedRbp : UInt64)
    (resources : TextLatinStreamResources owned caller base origin bytes)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536)
    (stackOwned : ∀ offset : Nat, offset∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] → base+Int64.ofNat offset≠stop) :
    ∀ steps, safePrefix textMachine
      (TextLatinCompleteResult owned caller base stop origin bytes initial pending savedRbx savedRbp)
      steps ⟨⟨caller,base+216⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_complete_world owned caller base stop origin bytes initial pending savedRbx savedRbp resources
    positive sourceRegister endingRegister bufferRegister descriptor pendingAt countWord slots bound stackOwned
    rbxWord rbpWord returnWord outside)

theorem text_latin_complete_witness (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (savedRbx savedRbp : UInt64)
    (resources : TextLatinStreamResources owned caller base origin bytes)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536)
    (stackOwned : ∀ offset : Nat, offset∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] → base+Int64.ofNat offset≠stop) :
    ∃ final : WorldState ProcessWorld,
      TextLatinCompleteResult owned caller base stop origin bytes initial pending savedRbx savedRbp final :=
  text_eventually_witness _ _ (text_latin_complete_world owned caller base stop origin bytes initial pending savedRbx savedRbp resources
    positive sourceRegister endingRegister bufferRegister descriptor pendingAt countWord slots bound stackOwned
    rbxWord rbpWord returnWord outside)

end Mochi.Machine.Mread
