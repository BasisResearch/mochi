import MochiMread.TextLatinStreamLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def TextLatinBodyResult (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+267 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ remaining : ByteArray, TextLatinCursor owned caller base origin bytes bytes.size remaining final ∧
      final.world.output.stdout.toList ++ remaining.toList=
        (initial.stdout.toList ++ pending.toList) ++ (Mochi.Disk.R2.Read.latin1 bytes).toList) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ rest : List UInt8, final.world.output.stdout.toList ++ rest=
      (initial.stdout.toList ++ pending.toList) ++ (Mochi.Disk.R2.Read.latin1 bytes).toList)

theorem text_latin_stream_start_eq_body (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray) :
    TextLatinStreamResult owned caller base origin bytes initial 0 pending=
      TextLatinBodyResult owned caller base origin bytes initial pending := by
  funext final
  simp only [TextLatinStreamResult,TextLatinBodyResult,text_latin_fold_accumulator,
    Mochi.Impl.BA.toList_append,List.append_assoc]

/-- The complete native streaming body refines the unchanged old Latin decoder, including both capacity branches and all partial writes. -/
theorem text_latin_body_world (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (resources : TextLatinStreamResources owned caller base origin bytes)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536) :
    Eventually textMachine (TextLatinBodyResult owned caller base origin bytes initial pending)
      ⟨⟨caller,base+216⟩,⟨initial,none⟩⟩ := by
  have cursor : TextLatinCursor owned caller base origin bytes 0 pending
      ⟨⟨caller,base+216⟩,⟨initial,none⟩⟩ :=
    ⟨StringFrame.refl owned caller,by simpa only [show UInt64.ofNat 0=0 by rfl,UInt64.add_zero] using sourceRegister,
      endingRegister,bufferRegister,descriptor,pendingAt,countWord,slots,bound,rfl⟩
  rw [←text_latin_stream_start_eq_body]
  exact text_latin_stream_loop_world owned caller base origin bytes resources bytes.size 0 pending
    ⟨⟨caller,base+216⟩,⟨initial,none⟩⟩ positive (by omega) rfl cursor

theorem text_latin_body_safe (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (resources : TextLatinStreamResources owned caller base origin bytes)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536) :
    ∀ steps, safePrefix textMachine (TextLatinBodyResult owned caller base origin bytes initial pending)
      steps ⟨⟨caller,base+216⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_body_world owned caller base origin bytes initial pending resources positive
    sourceRegister endingRegister bufferRegister descriptor pendingAt countWord slots bound)

theorem text_latin_body_witness (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (resources : TextLatinStreamResources owned caller base origin bytes)
    (positive : 0<bytes.size) (sourceRegister : caller.regs.r8=origin)
    (endingRegister : caller.regs.r9=origin+UInt64.ofNat bytes.size)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536) :
    ∃ final : WorldState ProcessWorld,
      TextLatinBodyResult owned caller base origin bytes initial pending final :=
  text_eventually_witness _ _ (text_latin_body_world owned caller base origin bytes initial pending resources positive
    sourceRegister endingRegister bufferRegister descriptor pendingAt countWord slots bound)

end Mochi.Machine.Mread
